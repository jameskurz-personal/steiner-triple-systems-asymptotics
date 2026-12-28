module

public import StsV4.Host.Tests
public import StsV4.Prob.Freedman

/-!
# Smoothing by alternating cycles at one point

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Section 7.3 of *The Asymptotic Number of Steiner Triple Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760).

**The engine**, shared with `Host/RandomGraph`.
* `run_stat`: the deviation of one statistic with a drift towards its mean, from
  `Prob.Freedman.stopped`.
* `Moves`, `Moves.kernel`: the symmetric kernel of a set of reversible moves. Transitions from and to
  states with too many moves are suppressed.
* `Rates`, `stat_rect`, `stat_fixed`, `stat_rows`: the rates (7.5) imply the drift and the variance in
  (7.6) and (7.7).
* `smoothing_engine`: after enough steps all tests hold outside a negligible probability.

**The rooted alternating cycles.**
* `cyc_swap`, `cycleMoves`: the move of a rooted cycle is an exchange of prescriptions
  (`Local/Toggles`), and it is reversed by the rotated cycle.
* `count_link`, `count_step`, `cycle_rates`: the exact proposal counts and the rates (7.5).
* `cycle_smoothing`: from every packing in `𝒢_{a'}(F)` the chain reaches `𝒢_a(F)`.
* `smoothing_scale`, `lemma_7_3`, `lemma_7_3_uniform`: **Lemma 7.3**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Host
open Finset

/-! ### A Markov chain with a drift towards the mean

`K` is a stochastic matrix on a finite set. The chain is followed until it leaves the set `L`. -/

section Chain

open StsV4.Prob.Freedman

variable {Ω : Type} [Fintype Ω]

open Classical in
/-- The probability that the chain is in `E` after `n` steps. -/
noncomputable def iter (K : Ω → Ω → ℝ) (E : Ω → Prop) : ℕ → Ω → ℝ
  | 0, x => if E x then 1 else 0
  | n + 1, x => ∑ y, K x y * iter K E n y

open Classical in
/-- The probability that the chain is in `E` after `n` steps and in `L` before. -/
noncomputable def run (K : Ω → Ω → ℝ) (L E : Ω → Prop) : ℕ → Ω → ℝ
  | 0, x => if E x then 1 else 0
  | n + 1, x => if L x then ∑ y, K x y * run K L E n y else 0

/-- A stochastic matrix. -/
structure Stoch (K : Ω → Ω → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  mass : ∀ x, ∑ y, K x y = 1

variable {K : Ω → Ω → ℝ} (hK : Stoch K) {L E : Ω → Prop}

include hK

lemma iter_nonneg (E : Ω → Prop) (n : ℕ) (x : Ω) : 0 ≤ iter K E n x := by
  induction n generalizing x with
  | zero => rw [iter]; split_ifs <;> norm_num
  | succ n ih => rw [iter]; exact sum_nonneg fun y _ => mul_nonneg (hK.nonneg x y) (ih y)

lemma iter_le_one (E : Ω → Prop) (n : ℕ) (x : Ω) : iter K E n x ≤ 1 := by
  induction n generalizing x with
  | zero => rw [iter]; split_ifs <;> norm_num
  | succ n ih =>
    rw [iter, ← hK.mass x]
    exact sum_le_sum fun y _ => mul_le_of_le_one_right (hK.nonneg x y) (ih y)

lemma iter_compl (E : Ω → Prop) (n : ℕ) (x : Ω) :
    iter K E n x + iter K (fun x => ¬E x) n x = 1 := by
  induction n generalizing x with
  | zero => rw [iter, iter]; by_cases h : E x <;> simp [h]
  | succ n ih =>
    rw [iter, iter, ← sum_add_distrib, ← hK.mass x]
    exact sum_congr rfl fun y _ => by rw [← mul_add, ih, mul_one]

lemma run_nonneg (L E : Ω → Prop) (n : ℕ) (x : Ω) : 0 ≤ run K L E n x := by
  induction n generalizing x with
  | zero => rw [run]; split_ifs <;> norm_num
  | succ n ih =>
    rw [run]; split_ifs
    · exact sum_nonneg fun y _ => mul_nonneg (hK.nonneg x y) (ih y)
    · exact le_rfl

/-- Either the chain leaves `L` at some time before `n`, or it is followed up to the time `n`. -/
lemma iter_le_run (L E : Ω → Prop) (n : ℕ) (x : Ω) : iter K E n x ≤
    ∑ i ∈ range n, run K L (fun x => ¬L x) i x + run K L E n x := by
  induction n generalizing x with
  | zero => simp [iter, run]
  | succ n ih =>
    by_cases hx : L x
    · rw [sum_range_succ']
      have h0 : run K L (fun x => ¬L x) 0 x = 0 := by simp [run, hx]
      have h1 : ∀ i E', run K L E' (i + 1) x = ∑ y, K x y * run K L E' i y := fun i E' => by
        rw [run, ite_eq_left hx]
      simp only [h0, h1, add_zero]
      rw [iter, sum_comm, ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_sum, ← mul_add]
      exact mul_le_mul_of_nonneg_left (ih y) (hK.nonneg x y)
    · refine (iter_le_one hK E _ x).trans ?_
      have h0 : run K L (fun x => ¬L x) 0 x = 1 := by simp [run, hx]
      have h1 : run K L (fun x => ¬L x) 0 x ≤ ∑ i ∈ range (n + 1), run K L (fun x => ¬L x) i x :=
        single_le_sum (f := fun i => run K L (fun x => ¬L x) i x)
          (fun i _ => run_nonneg hK _ _ i x) (mem_range.2 (Nat.succ_pos n))
      have h2 := run_nonneg hK L E (n + 1) x
      linarith

/-- The union bound. -/
lemma run_le_sum {ι : Type} (s : Finset ι) (E' : ι → Ω → Prop) (h : ∀ x, E x → ∃ i ∈ s, E' i x)
    (n : ℕ) (x : Ω) : run K L E n x ≤ ∑ i ∈ s, run K L (E' i) n x := by
  classical
  induction n generalizing x with
  | zero =>
    have h0 : ∀ i ∈ s, 0 ≤ run K L (E' i) 0 x := fun i _ => run_nonneg hK _ _ _ _
    by_cases hx : E x
    · obtain ⟨i, hi, h1⟩ := h x hx
      refine le_trans (le_of_eq ?_) (single_le_sum h0 hi)
      simp [run, hx, h1]
    · refine le_trans (le_of_eq ?_) (sum_nonneg h0)
      simp [run, hx]
  | succ n ih =>
    by_cases hx : L x
    · simp only [run, ite_eq_left hx]
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ih y) (hK.nonneg x y)
    · simp [run, hx]

/-- Column sums: for a doubly stochastic matrix the uniform law is stationary. -/
lemma sum_iter (hc : ∀ y, ∑ x, K x y = 1) (E : Ω → Prop) (n : ℕ) :
    ∑ x, iter K E n x = ∑ x, iter K E 0 x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    simp only [iter]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [← sum_mul, hc, one_mul]

/-! #### One statistic -/

variable {Y : Ω → ℝ} {ρ r M v : ℝ}

/-- The hypotheses on a statistic `Y`: in `L` it has the drift `-ρ Y + O(r)` upwards, its steps are at
most `M` and have second moment at most `v`. -/
structure Stat (K : Ω → Ω → ℝ) (L : Ω → Prop) (Y : Ω → ℝ) (ρ r M v : ℝ) : Prop where
  drift : ∀ x, L x → ∑ y, K x y * (Y y - Y x) ≤ -ρ * Y x + r
  step : ∀ x, L x → ∀ y, K x y ≠ 0 → |Y y - Y x| ≤ M
  var : ∀ x, L x → ∑ y, K x y * (Y y - Y x) ^ 2 ≤ v

open Classical in
/-- The weighted and centred increments. -/
noncomputable def incr (K : Ω → Ω → ℝ) (L : Ω → Prop) (Y : Ω → ℝ) (ρ : ℝ) (n : ℕ) (x y : Ω) : ℝ :=
  if L x ∧ K x y ≠ 0 then (1 - ρ) ^ n * (Y y - Y x - ∑ z, K x z * (Y z - Y x)) else 0

omit hK in
lemma incr_eq {n : ℕ} {x : Ω} (hx : L x) (y : Ω) : K x y * incr K L Y ρ n x y =
    K x y * ((1 - ρ) ^ n * (Y y - Y x - ∑ z, K x z * (Y z - Y x))) := by
  by_cases h : K x y = 0
  · rw [h, zero_mul, zero_mul]
  · rw [incr, ite_eq_left ⟨hx, h⟩]

lemma sum_incr (n : ℕ) (x : Ω) : ∑ y, K x y * incr K L Y ρ n x y = 0 := by
  by_cases hx : L x
  · simp only [incr_eq hx]
    have h : ∀ y, K x y * ((1 - ρ) ^ n * (Y y - Y x - ∑ z, K x z * (Y z - Y x))) =
        (1 - ρ) ^ n * (K x y * (Y y - Y x)) -
          K x y * ((1 - ρ) ^ n * ∑ z, K x z * (Y z - Y x)) := fun y => by ring
    simp only [h]
    rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hK.mass, one_mul, sub_self]
  · simp [incr, hx]

lemma abs_incr_le (hY : Stat K L Y ρ r M v) (h0 : 0 ≤ 1 - ρ) (h1 : 1 - ρ ≤ 1) (hM : 0 ≤ M) (n : ℕ)
    (x y : Ω) : |incr K L Y ρ n x y| ≤ 2 * M := by
  rw [incr]
  split_ifs with h
  · have h2 : |∑ z, K x z * (Y z - Y x)| ≤ M := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ z, K x z * M := by
            refine sum_le_sum fun z _ => ?_
            rw [abs_mul, abs_of_nonneg (hK.nonneg x z)]
            by_cases hz : K x z = 0
            · rw [hz, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (hY.step x h.1 z hz) (hK.nonneg x z)
        _ = M := by rw [← sum_mul, hK.mass, one_mul]
    have h3 := hY.step x h.1 y h.2
    rw [abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0 h1)).trans ?_
    exact (abs_sub _ _).trans (by linarith)
  · rw [abs_zero]; linarith

/-- The martingale part of the statistic. -/
noncomputable def noise (hY : Stat K L Y ρ r M v) (h0 : 0 ≤ 1 - ρ) (h1 : 1 - ρ ≤ 1) (hM : 0 ≤ M) :
    Prob.Freedman.Chain Ω (2 * M) where
  K _ := K
  Z := incr K L Y ρ
  nonneg _ := hK.nonneg
  mass _ := hK.mass
  drift n x := (sum_incr hK n x).le
  bound := abs_incr_le hK hY h0 h1 hM

lemma variation_noise_le (hY : Stat K L Y ρ r M v) (h0 : 0 ≤ 1 - ρ) (h1 : 1 - ρ ≤ 1) (hM : 0 ≤ M)
    (n : ℕ) {x : Ω} (hx : L x) : variation (noise hK hY h0 h1 hM) n x ≤ (1 - ρ) ^ n * v := by
  set μ := ∑ z, K x z * (Y z - Y x) with hμ
  have h2 : variation (noise hK hY h0 h1 hM) n x =
      ((1 - ρ) ^ n) ^ 2 * (∑ y, K x y * (Y y - Y x) ^ 2 - μ ^ 2) := by
    have h3 : ∀ y, K x y * incr K L Y ρ n x y ^ 2 =
        ((1 - ρ) ^ n) ^ 2 * (K x y * (Y y - Y x) ^ 2 - 2 * μ * (K x y * (Y y - Y x)) + μ ^ 2 * K x y) := by
      intro y
      rw [sq, ← mul_assoc, incr_eq hx]
      by_cases h : K x y = 0
      · rw [h]; ring
      · rw [incr, ite_eq_left ⟨hx, h⟩, ← hμ]; ring
    change ∑ y, K x y * incr K L Y ρ n x y ^ 2 = _
    simp only [h3]
    rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hK.mass, ← hμ]
    ring
  have h4 : ((1 - ρ) ^ n) ^ 2 ≤ (1 - ρ) ^ n := by
    rw [sq]; exact mul_le_of_le_one_left (pow_nonneg h0 n) (pow_le_one₀ h0 h1)
  have h5 : 0 ≤ ∑ y, K x y * (Y y - Y x) ^ 2 :=
    sum_nonneg fun y _ => mul_nonneg (hK.nonneg x y) (sq_nonneg _)
  rw [h2]
  calc _ ≤ ((1 - ρ) ^ n) ^ 2 * v :=
        mul_le_mul_of_nonneg_left (by linarith [hY.var x hx, sq_nonneg μ]) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (h5.trans (hY.var x hx))

open Classical in
lemma budget_noise (hY : Stat K L Y ρ r M v) (h0 : 0 ≤ 1 - ρ) (h1 : 1 - ρ ≤ 1) (hM : 0 ≤ M)
    (hv : 0 ≤ v) (n : ℕ) (x : Ω) (w : ℝ) (hw : v * ∑ j ∈ range n, (1 - ρ) ^ j ≤ w) :
    Budget (noise hK hY h0 h1 hM) (fun _ x => ¬L x) n x w := by
  have hs : ∀ n, 0 ≤ ∑ j ∈ range n, (1 - ρ) ^ j := fun n => sum_nonneg fun j _ => pow_nonneg h0 j
  induction n generalizing x w with
  | zero => rw [Budget]; simpa using hw
  | succ n ih =>
    rw [Budget]
    refine ⟨(mul_nonneg hv (hs _)).trans hw, fun hx y _ => ih y _ ?_⟩
    have h2 := variation_noise_le hK hY h0 h1 hM n (not_not.1 hx)
    rw [sum_range_succ, mul_add] at hw
    linarith

lemma terminal_nonneg {M : ℝ} (A : Prob.Freedman.Chain Ω M) (stop : ℕ → Ω → Prop)
    [∀ n, DecidablePred (stop n)] (p : ℝ → Prop) [DecidablePred p] (n : ℕ) (x : Ω) (s : ℝ) :
    0 ≤ terminal A stop p n x s := by
  induction n generalizing x s with
  | zero => rw [terminal]; split_ifs <;> norm_num
  | succ n ih =>
    rw [terminal]
    split_ifs
    · norm_num
    · norm_num
    · exact sum_nonneg fun y _ => mul_nonneg (A.nonneg n x y) (ih _ _)

open Classical in
/-- The statistic is bounded by the initial value, the drift errors and the noise. -/
lemma run_le_terminal (hY : Stat K L Y ρ r M v) (h0 : 0 ≤ 1 - ρ) (h1 : 1 - ρ ≤ 1) (hM : 0 ≤ M)
    {b e : ℝ} (n : ℕ) (x : Ω) (s : ℝ)
    (h : (1 - ρ) ^ n * Y x + r * ∑ j ∈ range n, (1 - ρ) ^ j ≤ s + e) :
    run K L (fun x => b < Y x) n x ≤
      terminal (noise hK hY h0 h1 hM) (fun _ x => ¬L x) (fun z => b - e ≤ z) n x s := by
  induction n generalizing x s with
  | zero =>
    rw [run, terminal]
    by_cases hx : b < Y x
    · have h2 : b - e ≤ s := by simp at h; linarith
      rw [ite_eq_left hx, ite_eq_left h2]
    · rw [ite_eq_right hx]; split_ifs <;> norm_num
  | succ n ih =>
    by_cases hx : L x
    · rw [run, terminal, ite_eq_left hx, ite_eq_right (not_not.2 hx)]
      refine sum_le_sum fun y _ => ?_
      change _ ≤ K x y * _
      by_cases hy : K x y = 0
      · rw [hy, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left (ih y _ ?_) (hK.nonneg x y)
      change _ ≤ s + incr K L Y ρ n x y + e
      rw [incr, ite_eq_left ⟨hx, hy⟩]
      have h2 := mul_le_mul_of_nonneg_left (hY.drift x hx) (pow_nonneg h0 n)
      rw [sum_range_succ, pow_succ] at h
      nlinarith [h2, h]
    · rw [run, ite_eq_right hx]
      exact terminal_nonneg hK _ _ _ _ _ _

/-- **The deviation of one statistic**, by Freedman's inequality. -/
theorem run_stat (hY : Stat K L Y ρ r M v) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hv : 0 < v) {b u : ℝ} (hu : 0 ≤ u) (n : ℕ) (x : Ω)
    (h : (1 - ρ) ^ n * Y x + r / ρ + u ≤ b) :
    run K L (fun x => b < Y x) n x ≤ Real.exp (-u ^ 2 / (2 * (v / ρ + 2 * M * u / 3))) := by
  classical
  have h0 : 0 ≤ 1 - ρ := by linarith
  have h1 : 1 - ρ ≤ 1 := by linarith
  have hs : ∑ j ∈ range n, (1 - ρ) ^ j ≤ 1 / ρ := by
    have h2 := mul_neg_geom_sum (1 - ρ) n
    rw [le_div_iff₀ hρ]
    have h3 := pow_nonneg h0 n
    nlinarith
  have h2 := run_le_terminal hK hY h0 h1 hM (b := b) (e := b - u) n x 0 (by
    have h3 := mul_le_mul_of_nonneg_left hs hr
    rw [mul_one_div] at h3
    linarith)
  refine h2.trans ?_
  have h4 := stopped (noise hK hY h0 h1 hM) (fun _ x => ¬L x) (by positivity) (n := n) (x := x)
    (t := u) (V := v / ρ) hu (by positivity) (budget_noise hK hY h0 h1 hM hv.le n x _ (by
      have h3 := mul_le_mul_of_nonneg_left hs hv.le
      rwa [mul_one_div] at h3))
  rw [show b - (b - u) = u by ring]
  exact h4

end Chain

end StsV4.Host

namespace StsV4.Host
open Finset

/-! ### Kernels defined by reversible moves -/

section Moves

variable {Ω Mv : Type} [Fintype Ω] [Fintype Mv]

/-- A set of moves on `Ω` with an injective reversal. -/
structure Moves (Ω Mv : Type) where
  /-- the move is possible -/
  valid : Ω → Mv → Prop
  /-- the result of the move -/
  act : Ω → Mv → Ω
  /-- the reversed move -/
  inv : Mv → Mv
  inv_inj : Function.Injective inv
  valid_inv : ∀ x m, valid x m → valid (act x m) (inv m)
  act_inv : ∀ x m, valid x m → act (act x m) (inv m) = x

variable (μ : Moves Ω Mv)

namespace Moves

open Classical in
/-- The number of moves that are possible at `x`. -/
noncomputable def count (x : Ω) : ℕ := (univ.filter fun m => μ.valid x m).card

open Classical in
/-- The number of moves from `x` to `y`. -/
noncomputable def number (x y : Ω) : ℕ := (univ.filter fun m => μ.valid x m ∧ μ.act x m = y).card

lemma number_le (x y : Ω) : μ.number x y ≤ μ.number y x := by
  classical
  refine card_le_card_of_injOn μ.inv (fun m hm => ?_) fun m _ m' _ h => μ.inv_inj h
  obtain ⟨h1, h2⟩ := (mem_filter.1 hm).2
  refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
  · rw [← h2]; exact μ.valid_inv x m h1
  · rw [← h2]; exact μ.act_inv x m h1

lemma exists_of_number {x y : Ω} (h : μ.number x y ≠ 0) : ∃ m, μ.valid x m ∧ μ.act x m = y := by
  classical
  obtain ⟨m, hm⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
  exact ⟨m, (mem_filter.1 hm).2⟩

lemma number_symm (x y : Ω) : μ.number x y = μ.number y x := le_antisymm (μ.number_le x y) (μ.number_le y x)

/-- Sums over the moves at `x`. -/
lemma sum_number (x : Ω) (g : Ω → ℝ) [DecidablePred (μ.valid x)] :
    ∑ y, (μ.number x y : ℝ) * g y = ∑ m with μ.valid x m, g (μ.act x m) := by
  classical
  rw [← sum_fiberwise (univ.filter fun m => μ.valid x m) (fun m => μ.act x m)]
  refine sum_congr rfl fun y _ => ?_
  rw [filter_filter, sum_congr rfl (g := fun _ => g y) fun m hm => by rw [(mem_filter.1 hm).2.2],
    sum_const, nsmul_eq_mul, number]
  congr!

variable (q : ℝ)

open Classical in
/-- The transition rates: every move has probability `1 / q`, and the transitions from and to states
with more than `q` moves are suppressed. -/
noncomputable def rate (x y : Ω) : ℝ :=
  if (μ.count x : ℝ) ≤ q ∧ (μ.count y : ℝ) ≤ q then (μ.number x y : ℝ) / q else 0

open Classical in
/-- The transition kernel. With the remaining probability nothing happens. -/
noncomputable def kernel (x y : Ω) : ℝ :=
  μ.rate q x y + if x = y then 1 - ∑ z, μ.rate q x z else 0

variable {q} (hq : 0 < q)
include hq

lemma rate_nonneg (x y : Ω) : 0 ≤ μ.rate q x y := by
  unfold rate; split_ifs <;> positivity

lemma sum_rate_le (x : Ω) : ∑ y, μ.rate q x y ≤ 1 := by
  classical
  by_cases hx : (μ.count x : ℝ) ≤ q
  · have h1 : ∑ y, (μ.number x y : ℝ) = μ.count x := by
      have h := μ.sum_number x fun _ => 1
      simp only [mul_one, sum_const, nsmul_eq_mul] at h
      rw [h, count]
    calc _ ≤ ∑ y, (μ.number x y : ℝ) / q := by
          refine sum_le_sum fun y _ => ?_
          unfold rate
          split_ifs
          · exact le_rfl
          · positivity
      _ ≤ 1 := by rw [← sum_div, h1, div_le_one hq]; exact hx
  · simp [rate, hx]

omit hq in
lemma rate_symm (x y : Ω) : μ.rate q x y = μ.rate q y x := by
  unfold rate; rw [μ.number_symm x y]; exact if_congr and_comm rfl rfl

/-- The kernel is stochastic. -/
lemma stoch : Stoch (μ.kernel q) where
  nonneg x y := by
    unfold kernel
    have h1 := μ.rate_nonneg hq x y
    have h2 := μ.sum_rate_le hq x
    split_ifs <;> linarith
  mass x := by
    classical
    simp only [kernel, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    ring

omit hq in
/-- **The kernel is symmetric.** -/
lemma kernel_symm (x y : Ω) : μ.kernel q x y = μ.kernel q y x := by
  unfold kernel
  by_cases h : x = y
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    exact congrArg (· + 0) (μ.rate_symm x y)

lemma column (y : Ω) : ∑ x, μ.kernel q x y = 1 := by
  simp only [fun x => μ.kernel_symm (q := q) x y]
  exact (μ.stoch hq).mass y

omit hq in
/-- **The actual transition probabilities:** if neither `x` nor a state after one move from `x` is
suppressed, then the expectation of a function that vanishes at `x` is a sum over the moves. -/
lemma sum_kernel (x : Ω) (hx : (μ.count x : ℝ) ≤ q)
    (hy : ∀ m, μ.valid x m → (μ.count (μ.act x m) : ℝ) ≤ q) (g : Ω → ℝ) (hg : g x = 0)
    [DecidablePred (μ.valid x)] :
    ∑ y, μ.kernel q x y * g y = (∑ m with μ.valid x m, g (μ.act x m)) / q := by
  classical
  rw [← μ.sum_number, sum_div]
  refine sum_congr rfl fun y _ => ?_
  have h1 : μ.kernel q x y * g y = μ.rate q x y * g y := by
    unfold kernel
    by_cases h : x = y
    · rw [← h, hg, mul_zero, mul_zero]
    · rw [ite_eq_right h, add_zero]
  rw [h1, rate]
  by_cases hn : μ.number x y = 0
  · simp [hn]
  · obtain ⟨m, h3, h4⟩ := μ.exists_of_number hn
    rw [ite_eq_left ⟨hx, h4 ▸ hy m h3⟩]
    ring

omit hq in
lemma of_kernel_ne_zero {x y : Ω} (h : μ.kernel q x y ≠ 0) :
    y = x ∨ ∃ m, μ.valid x m ∧ μ.act x m = y := by
  classical
  by_cases hxy : x = y
  · exact Or.inl hxy.symm
  · right
    rw [kernel, ite_eq_right hxy, add_zero, rate] at h
    have hn : μ.number x y ≠ 0 := by
      intro h0
      rw [h0] at h
      simp at h
    exact μ.exists_of_number hn

end Moves

end Moves

end StsV4.Host

namespace StsV4.Host
open Finset

/-! ### The tests along a chain of graphs -/

section Engine

variable {V : Type} [Fintype V] [DecidableEq V] {Ω : Type} [Fintype Ω]

open Classical in
/-- The probability that the pair `uv` is added in one step. -/
noncomputable def padd (K : Ω → Ω → ℝ) (gr : Ω → SimpleGraph V) (x : Ω) (u v : V) : ℝ :=
  if (gr x).Adj u v then 0 else ∑ y, K x y * adj (gr y) u v

open Classical in
/-- The probability that the pair `uv` is deleted in one step. -/
noncomputable def pdel (K : Ω → Ω → ℝ) (gr : Ω → SimpleGraph V) (x : Ω) (u v : V) : ℝ :=
  if (gr x).Adj u v then ∑ y, K x y * (1 - adj (gr y) u v) else 0

/-- **The rates (7.5).** Outside the exceptional states every edge is deleted with probability
`λ (1 + O(ε))`, every other pair is added with probability at most `2 λ k / N`, and in every row the
deviations of the addition probabilities from `λ k / N` sum to `O(λ k ε)`. One step changes a bounded
number of pairs, and the added pairs form a matching. -/
structure Rates (K : Ω → Ω → ℝ) (gr : Ω → SimpleGraph V) (L : Ω → Prop) (k : ℕ) (lam ε : ℝ)
    (M₀ : ℕ) : Prop where
  deg : ∀ x u, ((nbh (gr x) u).card : ℝ) ≤ 2 * k
  del : ∀ x, L x → ∀ u v, (gr x).Adj u v → |pdel K gr x u v - lam| ≤ lam * ε
  add_pt : ∀ x, L x → ∀ u v, padd K gr x u v ≤ 2 * lam * (k / Fintype.card V)
  add_row : ∀ x, L x → ∀ u, ∑ v, |padd K gr x u v - lam * (k / Fintype.card V)| ≤ lam * k * ε
  jump : ∀ x, L x → ∀ y, K x y ≠ 0 → ∑ u, ∑ v, |adj (gr y) u v - adj (gr x) u v| ≤ M₀
  matching : ∀ x, L x → ∀ y, K x y ≠ 0 → ∀ u v z, u ≠ v → (gr y).Adj u z → (gr y).Adj v z →
    (gr x).Adj u z ∨ (gr x).Adj v z

variable {K : Ω → Ω → ℝ} {gr : Ω → SimpleGraph V} {L : Ω → Prop} {k : ℕ} {lam ε : ℝ} {M₀ : ℕ}

lemma padd_nonneg (hK : Stoch K) (x : Ω) (u v : V) : 0 ≤ padd K gr x u v := by
  unfold padd; split_ifs
  · exact le_rfl
  · exact sum_nonneg fun y _ => mul_nonneg (hK.nonneg x y) (adj_nonneg _ _ _)

lemma pdel_nonneg (hK : Stoch K) (x : Ω) (u v : V) : 0 ≤ pdel K gr x u v := by
  unfold pdel; split_ifs
  · exact sum_nonneg fun y _ => mul_nonneg (hK.nonneg x y) (by linarith [adj_le_one (gr y) u v])
  · exact le_rfl

lemma sum_change (x : Ω) (u v : V) : ∑ y, K x y * (adj (gr y) u v - adj (gr x) u v) =
    padd K gr x u v - pdel K gr x u v := by
  unfold padd pdel
  by_cases h : (gr x).Adj u v
  · rw [ite_eq_left h, ite_eq_left h, adj_of h, zero_sub, ← sum_neg_distrib]
    exact sum_congr rfl fun y _ => by ring
  · rw [ite_eq_right h, ite_eq_right h, adj_of_not h]
    simp

lemma sum_abs_change (x : Ω) (u v : V) : ∑ y, K x y * |adj (gr y) u v - adj (gr x) u v| =
    padd K gr x u v + pdel K gr x u v := by
  unfold padd pdel
  by_cases h : (gr x).Adj u v
  · rw [ite_eq_left h, ite_eq_left h, adj_of h, zero_add]
    refine sum_congr rfl fun y _ => ?_
    rw [abs_sub_comm, abs_of_nonneg (by linarith [adj_le_one (gr y) u v])]
  · rw [ite_eq_right h, ite_eq_right h, adj_of_not h, add_zero]
    refine sum_congr rfl fun y _ => ?_
    rw [sub_zero, abs_of_nonneg (adj_nonneg _ _ _)]

lemma sum_adj_univ (A : SimpleGraph V) (u : V) : ∑ v, adj A u v = ((nbh A u).card : ℝ) := by
  rw [sum_adj, inter_univ]

variable (hK : Stoch K) (H : Rates K gr L k lam ε M₀) (hl : 0 < lam) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
  (hN : (0 : ℝ) < Fintype.card V)
include hK H hl hε0 hε hN

omit hK hε hN in
lemma del_dev {x : Ω} (hx : L x) (u v : V) :
    |pdel K gr x u v - lam * adj (gr x) u v| ≤ lam * ε * adj (gr x) u v := by
  by_cases h : (gr x).Adj u v
  · rw [adj_of h, mul_one, mul_one]; exact H.del x hx u v h
  · rw [adj_of_not h, pdel, ite_eq_right h]; simp

/-- The expected number of changes in one row. -/
lemma row_change {x : Ω} (hx : L x) (u : V) :
    ∑ v, (padd K gr x u v + pdel K gr x u v) ≤ 6 * (lam * k) := by
  have h1 : ∑ v, padd K gr x u v ≤ lam * k + lam * k * ε := by
    have h2 : ∑ v, padd K gr x u v ≤
        ∑ v, (lam * (k / Fintype.card V) + |padd K gr x u v - lam * (k / Fintype.card V)|) :=
      sum_le_sum fun v _ => by linarith [le_abs_self (padd K gr x u v - lam * (k / Fintype.card V))]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ] at h2
    have h3 : (Fintype.card V : ℝ) * (lam * (k / Fintype.card V)) = lam * k := by field_simp
    linarith [H.add_row x hx u]
  have h2 : ∑ v, pdel K gr x u v ≤ (lam + lam * ε) * (2 * k) := by
    calc _ ≤ ∑ v, (lam + lam * ε) * adj (gr x) u v :=
          sum_le_sum fun v _ => by linarith [(abs_le.1 (del_dev H hl hε0 hx u v)).2]
      _ ≤ _ := by
          rw [← mul_sum, sum_adj_univ]
          exact mul_le_mul_of_nonneg_left (H.deg x u) (by positivity)
  have hk : 0 ≤ lam * k := by positivity
  rw [sum_add_distrib]
  nlinarith

/-- A statistic with steps at most `M₀` has second moment at most `M₀` times its first absolute
moment. -/
lemma second_moment {Y : Ω → ℝ} {x : Ω} {b : ℝ} (hs : ∀ y, K x y ≠ 0 → |Y y - Y x| ≤ M₀)
    (hb : ∑ y, K x y * |Y y - Y x| ≤ b) : ∑ y, K x y * (Y y - Y x) ^ 2 ≤ M₀ * b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases h : K x y = 0
  · rw [h]; simp
  · rw [← sq_abs, sq]
    have := hs y h
    have h2 := hK.nonneg x y
    calc K x y * (|Y y - Y x| * |Y y - Y x|) ≤ K x y * (M₀ * |Y y - Y x|) := by gcongr
      _ = _ := by ring

/-- **The rectangle statistic**, (7.6). -/
lemma stat_rect (S T : Finset V) {s : ℝ} (hs : |s| = 1) :
    Stat K L (fun x => s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card))) lam
      (3 * (lam * k * ε) * S.card) M₀ (M₀ * (6 * (lam * k) * S.card)) := by
  have hdiff : ∀ x y, s * (edgesIn (gr y) S T - k / Fintype.card V * (S.card * T.card)) -
      s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)) =
      s * ∑ u ∈ S, ∑ v ∈ T, (adj (gr y) u v - adj (gr x) u v) := by
    intro x y
    simp only [sum_sub_distrib]
    unfold edgesIn
    ring
  have habs : ∀ x y, |s * ∑ u ∈ S, ∑ v ∈ T, (adj (gr y) u v - adj (gr x) u v)| ≤
      ∑ u ∈ S, ∑ v ∈ T, |adj (gr y) u v - adj (gr x) u v| := by
    intro x y
    rw [abs_mul, hs, one_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => abs_sum_le_sum_abs _ _)
  have hstep : ∀ x, L x → ∀ y, K x y ≠ 0 →
      |s * (edgesIn (gr y) S T - k / Fintype.card V * (S.card * T.card)) -
        s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card))| ≤ M₀ := by
    intro x hx y hy
    rw [hdiff]
    refine (habs x y).trans (le_trans ?_ (H.jump x hx y hy))
    calc _ ≤ ∑ u ∈ S, ∑ v, |adj (gr y) u v - adj (gr x) u v| :=
          sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
            abs_nonneg _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
            sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨fun x hx => ?_, hstep, fun x hx => ?_⟩
  · simp only [hdiff]
    have e1 : ∑ y, K x y * (s * ∑ u ∈ S, ∑ v ∈ T, (adj (gr y) u v - adj (gr x) u v)) =
        s * ∑ u ∈ S, ∑ v ∈ T, (padd K gr x u v - pdel K gr x u v) := by
      simp only [← sum_change, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun y _ => by ring
    have e2 : s * ∑ u ∈ S, ∑ v ∈ T, (padd K gr x u v - pdel K gr x u v) =
        -lam * (s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card))) +
        s * ∑ u ∈ S, ∑ v ∈ T, ((padd K gr x u v - lam * (k / Fintype.card V)) -
          (pdel K gr x u v - lam * adj (gr x) u v)) := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, edgesIn, ← mul_sum]
      ring
    rw [e1, e2]
    refine add_le_add le_rfl ((le_abs_self _).trans ?_)
    rw [abs_mul, hs, one_mul]
    calc _ ≤ ∑ u ∈ S, ∑ v, (|padd K gr x u v - lam * (k / Fintype.card V)| +
          |pdel K gr x u v - lam * adj (gr x) u v|) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_sum fun v _ => abs_sub _ _).trans ?_
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ ≤ ∑ _u ∈ S, 3 * (lam * k * ε) := by
          refine sum_le_sum fun u _ => ?_
          rw [sum_add_distrib]
          have h1 := H.add_row x hx u
          have h2 : ∑ v, |pdel K gr x u v - lam * adj (gr x) u v| ≤ lam * ε * (2 * k) := by
            refine (sum_le_sum fun v _ => del_dev H hl hε0 hx u v).trans ?_
            rw [← mul_sum, sum_adj_univ]
            exact mul_le_mul_of_nonneg_left (H.deg x u) (by positivity)
          linarith
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  · refine second_moment hK H hl hε0 hε hN (Y := fun x =>
      s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card))) (hstep x hx) ?_
    simp only [hdiff]
    calc _ ≤ ∑ y, K x y * ∑ u ∈ S, ∑ v ∈ T, |adj (gr y) u v - adj (gr x) u v| :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (habs x y) (hK.nonneg x y)
      _ = ∑ u ∈ S, ∑ v ∈ T, (padd K gr x u v + pdel K gr x u v) := by
          simp only [← sum_abs_change, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun u _ => ?_
          rw [sum_comm]
      _ ≤ ∑ _u ∈ S, 6 * (lam * k) := by
          refine sum_le_sum fun u _ => le_trans ?_ (row_change hK H hl hε0 hε hN hx u)
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
            add_nonneg (padd_nonneg hK x u v) (pdel_nonneg hK x u v)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- **The intersection of a row with a fixed set**, (7.7). -/
lemma stat_fixed (u : V) (W : Finset V) :
    Stat K L (fun x => ∑ z ∈ W, adj (gr x) u z) (lam / 2) (2 * (lam * (k * W.card / Fintype.card V)))
      M₀ (M₀ * (12 * (lam * k))) := by
  have hstep : ∀ x, L x → ∀ y, K x y ≠ 0 →
      |∑ z ∈ W, adj (gr y) u z - ∑ z ∈ W, adj (gr x) u z| ≤ M₀ := by
    intro x hx y hy
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (H.jump x hx y hy))
    calc _ ≤ ∑ v, |adj (gr y) u v - adj (gr x) u v| :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
      _ ≤ _ := single_le_sum (f := fun u => ∑ v, |adj (gr y) u v - adj (gr x) u v|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ u)
  refine ⟨fun x hx => ?_, hstep, fun x hx => ?_⟩
  · simp only [← sum_sub_distrib]
    have e1 : ∑ y, K x y * ∑ z ∈ W, (adj (gr y) u z - adj (gr x) u z) =
        ∑ z ∈ W, (padd K gr x u z - pdel K gr x u z) := by
      simp only [← sum_change, mul_sum]
      rw [sum_comm]
    rw [e1]
    calc _ ≤ ∑ z ∈ W, (2 * lam * (k / Fintype.card V) + -(lam / 2) * adj (gr x) u z) := by
          refine sum_le_sum fun z _ => ?_
          have h1 := H.add_pt x hx u z
          have h2 := (abs_le.1 (del_dev H hl hε0 hx u z)).1
          have h3 := adj_nonneg (gr x) u z
          have h4 : lam * ε * adj (gr x) u z ≤ lam * (1 / 2) * adj (gr x) u z := by gcongr
          linarith
      _ = _ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
  · refine second_moment hK H hl hε0 hε hN (Y := fun x => ∑ z ∈ W, adj (gr x) u z) (hstep x hx) ?_
    simp only [← sum_sub_distrib]
    calc _ ≤ ∑ y, K x y * ∑ z, |adj (gr y) u z - adj (gr x) u z| :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _))
            (hK.nonneg x y)
      _ = ∑ z, (padd K gr x u z + pdel K gr x u z) := by
          simp only [← sum_abs_change, mul_sum]
          rw [sum_comm]
      _ ≤ _ := by
          have h1 := row_change hK H hl hε0 hε hN hx u
          have : 0 ≤ lam * k := by positivity
          linarith

omit hK H hl hε0 hε hN in
lemma card_inter_eq (A : SimpleGraph V) (u v : V) :
    ((nbh A u ∩ nbh A v).card : ℝ) = ∑ z, adj A u z * adj A v z := by
  rw [← sum_adj]
  rw [← sum_subset (subset_univ (nbh A v)) fun z _ hz => by
    rw [adj_of_not fun h => hz (mem_nbh.2 h), mul_zero]]
  exact sum_congr rfl fun z hz => by rw [adj_of (mem_nbh.1 hz), mul_one]

omit hK H hl hε0 hε hN in
lemma abs_mul_change (A B : SimpleGraph V) (u v z : V) :
    |adj B u z * adj B v z - adj A u z * adj A v z| ≤
      |adj B u z - adj A u z| + |adj B v z - adj A v z| := by
  have e : adj B u z * adj B v z - adj A u z * adj A v z =
      (adj B u z - adj A u z) * adj B v z + adj A u z * (adj B v z - adj A v z) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (adj_nonneg B v z)]
    exact mul_le_of_le_one_right (abs_nonneg _) (adj_le_one _ _ _)
  · rw [abs_mul, abs_of_nonneg (adj_nonneg A u z)]
    exact mul_le_of_le_one_left (abs_nonneg _) (adj_le_one _ _ _)

/-- **The intersection of two rows**, (7.7). -/
lemma stat_rows {u v : V} (huv : u ≠ v) :
    Stat K L (fun x => ∑ z, adj (gr x) u z * adj (gr x) v z) (lam / 2)
      (8 * (lam * (k * k / Fintype.card V))) M₀ (M₀ * (12 * (lam * k))) := by
  have habs : ∀ x y, |∑ z, adj (gr y) u z * adj (gr y) v z - ∑ z, adj (gr x) u z * adj (gr x) v z| ≤
      ∑ z, (|adj (gr y) u z - adj (gr x) u z| + |adj (gr y) v z - adj (gr x) v z|) := by
    intro x y
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => abs_mul_change _ _ u v z)
  have hstep : ∀ x, L x → ∀ y, K x y ≠ 0 →
      |∑ z, adj (gr y) u z * adj (gr y) v z - ∑ z, adj (gr x) u z * adj (gr x) v z| ≤ M₀ := by
    intro x hx y hy
    refine (habs x y).trans (le_trans ?_ (H.jump x hx y hy))
    rw [sum_add_distrib]
    have h1 := sum_le_sum_of_subset_of_nonneg (subset_univ ({u, v} : Finset V))
      (f := fun u => ∑ z, |adj (gr y) u z - adj (gr x) u z|)
      (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    rwa [sum_pair huv] at h1
  refine ⟨fun x hx => ?_, hstep, fun x hx => ?_⟩
  · simp only [← sum_sub_distrib, mul_sum]
    rw [sum_comm]
    have key : ∀ z, ∑ y, K x y * (adj (gr y) u z * adj (gr y) v z - adj (gr x) u z * adj (gr x) v z) ≤
        -(lam / 2) * (adj (gr x) u z * adj (gr x) v z) +
          2 * lam * (k / Fintype.card V) * (adj (gr x) u z + adj (gr x) v z) := by
      intro z
      have hpos : 0 ≤ 2 * lam * (k / Fintype.card V) := by positivity
      have hsw : ∀ w w', (gr x).Adj w z → ¬(gr x).Adj w' z →
          ∑ y, K x y * (adj (gr y) w z * adj (gr y) w' z) ≤ 2 * lam * (k / Fintype.card V) := by
        intro w w' _ hw'
        have h := H.add_pt x hx w' z
        rw [padd, ite_eq_right hw'] at h
        exact (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (adj_nonneg _ _ _) (adj_le_one _ _ _)) (hK.nonneg x y)).trans h
      by_cases hu : (gr x).Adj u z <;> by_cases hv : (gr x).Adj v z
      · rw [adj_of hu, adj_of hv]
        have h1 : ∑ y, K x y * (adj (gr y) u z * adj (gr y) v z - 1 * 1) ≤ -pdel K gr x u z := by
          rw [pdel, ite_eq_left hu, ← sum_neg_distrib]
          refine sum_le_sum fun y _ => ?_
          have h2 : adj (gr y) u z * adj (gr y) v z ≤ adj (gr y) u z :=
            mul_le_of_le_one_right (adj_nonneg _ _ _) (adj_le_one _ _ _)
          have h3 := mul_le_mul_of_nonneg_left h2 (hK.nonneg x y)
          linarith
        have h2 := (abs_le.1 (H.del x hx u z hu)).1
        have h3 : lam * ε ≤ lam * (1 / 2) := by gcongr
        refine h1.trans ?_
        linarith
      · rw [adj_of hu, adj_of_not hv]
        simp only [mul_zero, sub_zero, add_zero, mul_one, zero_add]
        exact hsw u v hu hv
      · rw [adj_of_not hu, adj_of hv]
        simp only [sub_zero, zero_add, mul_one, mul_zero]
        simp only [mul_comm (adj _ u z)]
        exact hsw v u hv hu
      · rw [adj_of_not hu, adj_of_not hv]
        simp only [mul_zero, sub_zero, add_zero]
        refine le_of_eq (sum_eq_zero fun y _ => ?_)
        by_cases hy : K x y = 0
        · rw [hy, zero_mul]
        · by_cases h1 : (gr y).Adj u z
          · by_cases h2 : (gr y).Adj v z
            · exact absurd (H.matching x hx y hy u v z huv h1 h2) (by tauto)
            · rw [adj_of_not h2, mul_zero, mul_zero]
          · rw [adj_of_not h1, zero_mul, mul_zero]
    refine (sum_le_sum fun z _ => key z).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_adj_univ, sum_adj_univ]
    have h1 := H.deg x u
    have h2 := H.deg x v
    have hpos : 0 ≤ 2 * lam * (k / Fintype.card V) := by positivity
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hpos
    have h4 : 2 * lam * (k / Fintype.card V) * (2 * k + 2 * k) = 8 * (lam * (k * k / Fintype.card V)) := by
      ring
    rw [mul_sum]
    linarith
  · refine second_moment hK H hl hε0 hε hN (Y := fun x => ∑ z, adj (gr x) u z * adj (gr x) v z)
      (hstep x hx) ?_
    calc _ ≤ ∑ y, K x y *
          ∑ z, (|adj (gr y) u z - adj (gr x) u z| + |adj (gr y) v z - adj (gr x) v z|) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (habs x y) (hK.nonneg x y)
      _ = ∑ z, (padd K gr x u z + pdel K gr x u z) + ∑ z, (padd K gr x v z + pdel K gr x v z) := by
          simp only [← sum_abs_change, mul_sum, mul_add, sum_add_distrib]
          congr 1 <;> rw [sum_comm]
      _ ≤ _ := by
          have h1 := row_change hK H hl hε0 hε hN hx u
          have h2 := row_change hK H hl hε0 hε hN hx v
          linarith

end Engine

end StsV4.Host

namespace StsV4.Host
open Finset

/-! ### The smoothing theorem for a chain of graphs -/

section Smoothing

/-- The sum of `r^{|S|}` over the nonempty sets. -/
lemma sum_nonempty_pow {V : Type} [Fintype V] [DecidableEq V] {r : ℝ} (hr : 0 ≤ r)
    (h : Fintype.card V * r ≤ 1 / 2) :
    ∑ S ∈ (univ : Finset (Finset V)).erase ∅, r ^ S.card ≤ 2 * (Fintype.card V * r) := by
  have h1 : ∑ S : Finset V, r ^ S.card = (r + 1) ^ Fintype.card V := by
    have h2 := Finset.sum_pow_mul_eq_add_pow r 1 (univ : Finset V)
    simpa using h2
  have h2 := add_sum_erase (univ : Finset (Finset V)) (fun S => r ^ S.card) (mem_univ ∅)
  simp only [card_empty, pow_zero] at h2
  set y := Fintype.card V * r with hy
  have hy0 : 0 ≤ y := by positivity
  have h3 : (r + 1) ^ Fintype.card V ≤ Real.exp y := by
    calc (r + 1) ^ Fintype.card V ≤ Real.exp r ^ Fintype.card V := by
          gcongr; exact Real.add_one_le_exp r
      _ = Real.exp y := by rw [← Real.exp_natCast_mul]
  have h4 : Real.exp y ≤ 1 + 2 * y := by
    have h5 := Real.add_one_le_exp (-y)
    rw [Real.exp_neg] at h5
    have h6 := Real.exp_pos y
    have h7 : (-y + 1) * Real.exp y ≤ 1 := by
      calc _ ≤ (Real.exp y)⁻¹ * Real.exp y := by gcongr
        _ = 1 := inv_mul_cancel₀ h6.ne'
    nlinarith
  linarith

variable {V : Type} [Fintype V] [DecidableEq V] {Ω : Type} [Fintype Ω]
  {K : Ω → Ω → ℝ} {gr : Ω → SimpleGraph V} {L : Ω → Prop} {k R M₀ : ℕ} {lam ε t a : ℝ}

lemma run_or (hK : Stoch K) (E E' : Ω → Prop) (n : ℕ) (x : Ω) :
    run K L (fun x => E x ∨ E' x) n x ≤ run K L E n x + run K L E' n x := by
  have h := run_le_sum hK (L := L) (E := fun x => E x ∨ E' x) (univ : Finset Bool)
    (fun b => if b then E else E') (fun x hx => by
      rcases hx with hx | hx
      · exact ⟨true, mem_univ _, hx⟩
      · exact ⟨false, mem_univ _, hx⟩) n x
  simpa using h

lemma run_mono (hK : Stoch K) {E E' : Ω → Prop} (h : ∀ x, E x → E' x) (n : ℕ) (x : Ω) :
    run K L E n x ≤ run K L E' n x := by
  have h := run_le_sum hK (L := L) (E := E) (univ : Finset Unit) (fun _ => E')
    (fun x hx => ⟨(), mem_univ _, h x hx⟩) n x
  simpa using h

/-- The exponent in the deviation bounds. -/
noncomputable def devConst (a : ℝ) (M₀ : ℕ) : ℝ := a ^ 2 / (200 * M₀)

variable (hs : Scale R t k (Fintype.card V)) (hK : Stoch K) (H : Rates K gr L k lam ε M₀)
  (hl : 0 < lam) (hl1 : lam ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hM : 1 ≤ M₀) (ha : 0 < a)
include hs hK H hl hl1 hε0 hε hM ha

/-- One rectangle. -/
lemma run_rect (hεa : 12 * (ε * t ^ 20) ≤ a * t ^ 18) {S T : Finset V} (hS : S.Nonempty)
    (hST : S.card ≤ T.card) {a' b : ℝ} (ha' : 0 ≤ a') (n : ℕ)
    (hb : (1 - lam / 2) ^ n * a' + 3 / 4 * a ≤ b) (x : Ω)
    (hx : |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)| ≤
      a' * t ^ 18 * √(S.card * T.card)) :
    run K L (fun x => b * t ^ 18 * √(S.card * T.card) <
      |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)|) n x ≤
      2 * Real.exp (-(devConst a M₀ * t ^ 16 * T.card)) := by
  have hN := hs.N_pos
  have hk := hs.k_pos
  have ht := hs.pos
  have hs0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hq0 : (S.card : ℝ) ≤ T.card := by exact_mod_cast hST
  have hT0 : (0 : ℝ) < T.card := by linarith
  have hM' : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM
  set D := √((S.card : ℝ) * T.card) with hD
  have hD2 : D ^ 2 = S.card * T.card := Real.sq_sqrt (by positivity)
  have hsD : (S.card : ℝ) ≤ D := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]; gcongr
  have hD0 : 0 < D := by linarith
  have hexp0 := Real.exp_pos (-(devConst a M₀ * t ^ 16 * T.card))
  have hb34 : 3 / 4 * a ≤ b := by
    have h1 : 0 ≤ (1 - lam / 2) ^ n * a' := mul_nonneg (pow_nonneg (by linarith) n) ha'
    linarith
  -- if the rectangle is very long, then the test holds for trivial reasons
  by_cases htriv : 4 * (t ^ 2 * S.card) ≤ a * D
  · have hfalse : ∀ x, ¬(b * t ^ 18 * D <
        |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)|) := by
      intro x
      rw [not_lt]
      have h1 : edgesIn (gr x) S T ≤ 2 * k * S.card := by
        calc _ ≤ ∑ _u ∈ S, 2 * (k : ℝ) := by
              refine sum_le_sum fun u _ => ?_
              rw [sum_adj]
              refine le_trans ?_ (H.deg x u)
              exact_mod_cast card_le_card inter_subset_left
          _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
      have h2 : (0 : ℝ) ≤ edgesIn (gr x) S T :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => adj_nonneg _ _ _
      have h3 : (k : ℝ) / Fintype.card V * (S.card * T.card) ≤ k * S.card := by
        have h4 : (T.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ T
        rw [div_mul_eq_mul_div, div_le_iff₀ hN]
        calc (k : ℝ) * (S.card * T.card) ≤ k * (S.card * Fintype.card V) := by gcongr
          _ = _ := by ring
      have h4 : 0 ≤ (k : ℝ) / Fintype.card V * (S.card * T.card) := by positivity
      have h5 : 3 * (k * (S.card : ℝ)) ≤ 3 / 4 * a * t ^ 18 * D := by
        rw [← hs.pow]
        calc 3 * (t ^ 20 * (S.card : ℝ)) = 3 / 4 * t ^ 18 * (4 * (t ^ 2 * S.card)) := by ring
          _ ≤ 3 / 4 * t ^ 18 * (a * D) := by gcongr
          _ = _ := by ring
      have h6 : 3 / 4 * a * t ^ 18 * D ≤ b * t ^ 18 * D := by gcongr
      rw [abs_le]
      constructor <;> nlinarith
    have h0 : ∀ n x, run K L (fun x => b * t ^ 18 * D <
        |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)|) n x = 0 := by
      intro n
      induction n with
      | zero => intro x; rw [run, ite_eq_right (hfalse x)]
      | succ n ih => intro x; rw [run]; simp [ih]
    rw [h0]; positivity
  push Not at htriv
  -- one side
  have side : ∀ s : ℝ, |s| = 1 → run K L (fun x => b * t ^ 18 * D <
      s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card))) n x ≤
      Real.exp (-(devConst a M₀ * t ^ 16 * T.card)) := by
    intro s hs1
    have hst := stat_rect hK H hl hε0 hε hN S T hs1
    set u := a / 2 * t ^ 18 * D with hu
    have hu0 : 0 ≤ u := by positivity
    have h1 := run_stat hK hst hl hl1 (by positivity) (by positivity)
      (by have : (0 : ℝ) < M₀ := by linarith
          positivity) hu0 n x (b := b * t ^ 18 * D) (by
      have e1 : 3 * (lam * k * ε) * (S.card : ℝ) / lam = 3 * (ε * t ^ 20) * S.card := by
        rw [← hs.pow]; field_simp
      have e2 : 3 * (ε * t ^ 20) * (S.card : ℝ) ≤ a / 4 * t ^ 18 * D := by
        calc 3 * (ε * t ^ 20) * (S.card : ℝ) ≤ (a * t ^ 18 / 4) * D := by
              refine mul_le_mul (by linarith) hsD hs0.le (by positivity)
          _ = _ := by ring
      have e3 : s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)) ≤
          a' * t ^ 18 * D := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hs1, one_mul]; exact hx
      have e4 : (1 - lam) ^ n ≤ (1 - lam / 2) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      have e5 : 0 ≤ (1 - lam) ^ n := pow_nonneg (by linarith) n
      have e6 : (1 - lam) ^ n * (s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card))) ≤
          (1 - lam / 2) ^ n * (a' * t ^ 18 * D) := by
        calc _ ≤ (1 - lam) ^ n * (a' * t ^ 18 * D) := by gcongr
          _ ≤ _ := by gcongr
      have e7 : ((1 - lam / 2) ^ n * a' + 3 / 4 * a) * (t ^ 18 * D) ≤ b * (t ^ 18 * D) := by gcongr
      rw [e1, hu]
      nlinarith)
    refine h1.trans (Real.exp_le_exp.2 ?_)
    rw [neg_div, neg_le_neg_iff]
    have hu2 : u ≤ 2 * (t ^ 20 * S.card) := by
      rw [hu]
      calc a / 2 * t ^ 18 * D = 1 / 2 * t ^ 18 * (a * D) := by ring
        _ ≤ 1 / 2 * t ^ 18 * (4 * (t ^ 2 * S.card)) := by gcongr
        _ = _ := by ring
    have hden : 2 * (M₀ * (6 * (lam * k) * S.card) / lam + 2 * M₀ * u / 3) ≤
        15 * M₀ * (t ^ 20 * S.card) := by
      have e1 : M₀ * (6 * (lam * k) * (S.card : ℝ)) / lam = 6 * M₀ * (t ^ 20 * S.card) := by
        rw [← hs.pow]; field_simp
      have e2 : 2 * M₀ * u / 3 ≤ 2 * M₀ * (2 * (t ^ 20 * S.card)) / 3 := by gcongr
      have e3 : 0 ≤ M₀ * (t ^ 20 * (S.card : ℝ)) := by positivity
      rw [e1]; linarith
    have hden0 : 0 < 2 * (M₀ * (6 * (lam * k) * S.card) / lam + 2 * M₀ * u / 3) := by positivity
    refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg u) hden0 hden)
    rw [hu, devConst, le_div_iff₀ (by positivity)]
    have e1 : (a / 2 * t ^ 18 * D) ^ 2 = a ^ 2 / 4 * t ^ 36 * (S.card * T.card) := by
      rw [mul_pow, hD2]; ring
    rw [e1]
    have e2 : a ^ 2 / (200 * M₀) * t ^ 16 * T.card * (15 * M₀ * (t ^ 20 * S.card)) =
        15 / 200 * (a ^ 2 * t ^ 36 * (S.card * T.card)) := by field_simp
    rw [e2]
    have e3 : 0 ≤ a ^ 2 * t ^ 36 * ((S.card : ℝ) * T.card) := by positivity
    linarith
  have h1 := run_mono (L := L) hK (E := fun x => b * t ^ 18 * D <
      |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)|)
    (E' := fun x => b * t ^ 18 * D <
        1 * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)) ∨
      b * t ^ 18 * D < (-1) * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)))
    (fun x hx => by rwa [one_mul, neg_one_mul, ← lt_abs]) n x
  have h2 := h1.trans (run_or (L := L) hK _ _ n x)
  linarith [side 1 (by simp), side (-1) (by simp)]

/-- A statistic with values of order `k^{7/10}`. -/
lemma run_row {Y : Ω → ℝ} {r : ℝ} (hr : 0 ≤ r) (hY : Stat K L Y (lam / 2) r M₀ (M₀ * (12 * (lam * k))))
    (hra : r / (lam / 2) ≤ a / 4 * t ^ 14) (hat : a ≤ t) {a' b : ℝ} (n : ℕ)
    (hb : (1 - lam / 2) ^ n * a' + 3 / 4 * a ≤ b) (x : Ω) (hx : Y x ≤ a' * t ^ 14) :
    run K L (fun x => b * t ^ 14 < Y x) n x ≤ Real.exp (-(devConst a M₀ * t ^ 8)) := by
  have hk := hs.k_pos
  have ht := hs.pos
  have hM' : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M₀ := by linarith
  set u := a / 2 * t ^ 14 with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 := run_stat hK hY (by linarith) (by linarith) hr (by positivity) (by positivity) hu0 n x
    (b := b * t ^ 14) (by
      have e5 : 0 ≤ (1 - lam / 2) ^ n := pow_nonneg (by linarith) n
      have e6 := mul_le_mul_of_nonneg_left hx e5
      have e7 : ((1 - lam / 2) ^ n * a' + 3 / 4 * a) * t ^ 14 ≤ b * t ^ 14 := by gcongr
      rw [hu]
      nlinarith)
  refine h1.trans (Real.exp_le_exp.2 ?_)
  rw [neg_div, neg_le_neg_iff]
  have hu2 : u ≤ t ^ 20 := by
    rw [hu]
    calc a / 2 * t ^ 14 ≤ t * t ^ 14 := by gcongr; linarith
      _ = t ^ 15 := by ring
      _ ≤ t ^ 20 := pow_le_pow_right₀ hs.one_le (by norm_num)
  have hden : 2 * (M₀ * (12 * (lam * k)) / (lam / 2) + 2 * M₀ * u / 3) ≤ 50 * M₀ * t ^ 20 := by
    have e1 : M₀ * (12 * (lam * k)) / (lam / 2) = 24 * M₀ * t ^ 20 := by
      rw [← hs.pow]; field_simp; ring
    have e2 : 2 * M₀ * u / 3 ≤ 2 * M₀ * t ^ 20 / 3 := by gcongr
    have e3 : 0 ≤ M₀ * t ^ 20 := by positivity
    rw [e1]; linarith
  have hden0 : 0 < 2 * (M₀ * (12 * (lam * k)) / (lam / 2) + 2 * M₀ * u / 3) := by positivity
  refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg u) hden0 hden)
  rw [hu, devConst, le_div_iff₀ (by positivity)]
  refine le_of_eq ?_
  field_simp
  ring

end Smoothing

end StsV4.Host

namespace StsV4.Host
open Finset

section Theorem

variable {V : Type} [Fintype V] [DecidableEq V] {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι]
  {K : Ω → Ω → ℝ} {gr : Ω → SimpleGraph V} {L : Ω → Prop} {k R M₀ : ℕ} {lam ε t a w : ℝ}
  {W : ι → Finset V}

lemma edgesIn_symm (A : SimpleGraph V) (S T : Finset V) : edgesIn A S T = edgesIn A T S := by
  unfold edgesIn
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => adj_symm A v u

/-- A graph that fails a test fails it for a rectangle that is at least as long as wide, for two rows,
or for a row and a fixed set. -/
lemma not_tests {b : ℝ} (hs : Scale R t k (Fintype.card V)) {A : SimpleGraph V}
    (h : ¬Tests k b W A) :
    (∃ S T : Finset V, S.Nonempty ∧ S.card ≤ T.card ∧ b * t ^ 18 * √(S.card * T.card) <
      |edgesIn A S T - k / Fintype.card V * (S.card * T.card)|) ∨
    (∃ p : V × V, p.1 ≠ p.2 ∧ b * t ^ 14 < ∑ z, adj A p.1 z * adj A p.2 z) ∨
    ∃ p : V × ι, b * t ^ 14 < ∑ z ∈ W p.2, adj A p.1 z := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2, h3⟩ := hn
  have key : ∀ S T : Finset V, S.card ≤ T.card →
      |edgesIn A S T - k / Fintype.card V * (S.card * T.card)| ≤ b * t ^ 18 * √(S.card * T.card) := by
    intro S T hST
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [edgesIn]
    · exact h1 S T hS hST
  refine h ⟨fun S T => ?_, fun u v huv => ?_, fun u i => ?_⟩
  · rw [hs.rpow_rect]
    rcases le_total S.card T.card with hST | hST
    · exact key S T hST
    · rw [edgesIn_symm, mul_comm (S.card : ℝ)]; exact key T S hST
  · rw [hs.rpow_row, card_inter_eq]; exact h2 (u, v) huv
  · rw [hs.rpow_row, ← sum_adj]; exact h3 (u, i)

/-- **All tests at one time.** -/
lemma run_tests (hs : Scale R t k (Fintype.card V)) (hK : Stoch K) (H : Rates K gr L k lam ε M₀)
    (hl : 0 < lam) (hl1 : lam ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hM : 1 ≤ M₀) (ha : 0 < a)
    (hεa : 12 * (ε * t ^ 20) ≤ a * t ^ 18) (hat : a ≤ t) (hw : ∀ i, ((W i).card : ℝ) ≤ w * k)
    (hat1 : 64 ≤ a * t) (hat2 : 16 * w ≤ a * t)
    (hlog : Fintype.card V * Real.exp (-(devConst a M₀ * t ^ 8 / 2)) ≤ 1 / 2)
    {a' b : ℝ} (ha' : 0 ≤ a') (n : ℕ) (hb : (1 - lam / 2) ^ n * a' + 3 / 4 * a ≤ b) (x : Ω)
    (hx : Tests k a' W (gr x)) :
    run K L (fun x => ¬Tests k b W (gr x)) n x ≤
      (8 * (Fintype.card V : ℝ) ^ 2 + (Fintype.card V : ℝ) ^ 2 + Fintype.card V * Fintype.card ι) *
        Real.exp (-(devConst a M₀ * t ^ 8)) := by
  classical
  have hN := hs.N_pos
  have hk := hs.k_pos
  have ht := hs.pos
  set c₀ := devConst a M₀ with hc₀
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀, devConst]; positivity
  set β := Real.exp (-(c₀ * t ^ 8)) with hβ
  have h1t14 : t ≤ t ^ 14 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 14 := pow_le_pow_right₀ hs.one_le (by norm_num)
  have hk2 : (k : ℝ) * k ≤ Fintype.card V := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hk.le) hs.k_mul_le
    rw [← hs.pow]; exact pow_le_pow_right₀ hs.one_le (by norm_num)
  -- the rectangles
  have hrect : run K L (fun x => ∃ S T : Finset V, S.Nonempty ∧ S.card ≤ T.card ∧
      b * t ^ 18 * √(S.card * T.card) <
        |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)|) n x ≤
      8 * (Fintype.card V : ℝ) ^ 2 * β := by
    set r := Real.exp (-(c₀ * t ^ 8 / 2)) with hr
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr2 : r ^ 2 = β := by rw [hr, hβ, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    set I := ((univ : Finset (Finset V)).erase ∅) ×ˢ ((univ : Finset (Finset V)).erase ∅) with hI
    have h1 := run_le_sum hK (L := L) (I.filter fun p => p.1.card ≤ p.2.card)
      (fun p x => b * t ^ 18 * √(p.1.card * p.2.card) <
        |edgesIn (gr x) p.1 p.2 - k / Fintype.card V * (p.1.card * p.2.card)|)
      (E := fun x => ∃ S T : Finset V, S.Nonempty ∧ S.card ≤ T.card ∧
        b * t ^ 18 * √(S.card * T.card) <
          |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)|)
      (fun x hx => by
        obtain ⟨S, T, hS, hST, h⟩ := hx
        have hT : T.Nonempty := card_pos.1 (lt_of_lt_of_le hS.card_pos hST)
        exact ⟨(S, T), mem_filter.2 ⟨mem_product.2 ⟨mem_erase.2 ⟨hS.ne_empty, mem_univ _⟩,
          mem_erase.2 ⟨hT.ne_empty, mem_univ _⟩⟩, hST⟩, h⟩) n x
    refine h1.trans ?_
    calc _ ≤ ∑ p ∈ I.filter fun p => p.1.card ≤ p.2.card, 2 * (r ^ p.1.card * r ^ p.2.card) := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
          have hS : p.1.Nonempty := ne_empty_iff_nonempty.1 (mem_erase.1 (mem_product.1 hp1).1).1
          have h2 := hx.rect p.1 p.2
          rw [hs.rpow_rect] at h2
          refine (run_rect hs hK H hl hl1 hε0 hε hM ha hεa hS hp2 ha' n hb x h2).trans ?_
          rw [← pow_add, hr, ← Real.exp_natCast_mul]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          have h3 : (p.1.card : ℝ) ≤ p.2.card := by exact_mod_cast hp2
          have h4 : t ^ 8 ≤ t ^ 16 := pow_le_pow_right₀ hs.one_le (by norm_num)
          have h5 : c₀ * t ^ 8 * p.2.card ≤ c₀ * t ^ 16 * p.2.card := by gcongr
          have h6 : 0 ≤ c₀ * t ^ 8 := by positivity
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left h3 h6]
      _ ≤ ∑ p ∈ I, 2 * (r ^ p.1.card * r ^ p.2.card) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = 2 * ((∑ S ∈ (univ : Finset (Finset V)).erase ∅, r ^ S.card) *
            ∑ S ∈ (univ : Finset (Finset V)).erase ∅, r ^ S.card) := by
          rw [← mul_sum, hI, sum_mul_sum, sum_product]
      _ ≤ 2 * ((2 * (Fintype.card V * r)) * (2 * (Fintype.card V * r))) := by
          have h2 := sum_nonempty_pow (V := V) hr0 hlog
          have h3 : 0 ≤ ∑ S ∈ (univ : Finset (Finset V)).erase ∅, r ^ S.card :=
            sum_nonneg fun _ _ => by positivity
          gcongr
      _ = _ := by rw [← hr2]; ring
  -- two rows
  have hrows : run K L (fun x => ∃ p : V × V, p.1 ≠ p.2 ∧
      b * t ^ 14 < ∑ z, adj (gr x) p.1 z * adj (gr x) p.2 z) n x ≤
      (Fintype.card V : ℝ) ^ 2 * β := by
    have h1 := run_le_sum hK (L := L) ((univ : Finset (V × V)).filter fun p => p.1 ≠ p.2)
      (fun p x => b * t ^ 14 < ∑ z, adj (gr x) p.1 z * adj (gr x) p.2 z)
      (E := fun x => ∃ p : V × V, p.1 ≠ p.2 ∧
        b * t ^ 14 < ∑ z, adj (gr x) p.1 z * adj (gr x) p.2 z)
      (fun x hx => by
        obtain ⟨p, hp, h⟩ := hx
        exact ⟨p, mem_filter.2 ⟨mem_univ _, hp⟩, h⟩) n x
    refine h1.trans ?_
    calc _ ≤ ∑ p ∈ (univ : Finset (V × V)).filter fun p => p.1 ≠ p.2, β := by
          refine sum_le_sum fun p hp => ?_
          refine run_row hs hK H hl hl1 hε0 hε hM ha (by positivity)
            (stat_rows hK H hl hε0 hε hN (mem_filter.1 hp).2) ?_ hat n hb x ?_
          · have e1 : 8 * (lam * (k * k / Fintype.card V)) / (lam / 2) =
                16 * (k * k / Fintype.card V) := by field_simp; ring
            rw [e1]
            have h2 : (k : ℝ) * k / Fintype.card V ≤ 1 := by rwa [div_le_one hN]
            calc 16 * ((k : ℝ) * k / Fintype.card V) ≤ 16 := by linarith
              _ ≤ a / 4 * t := by linarith
              _ ≤ _ := by gcongr
          · have h2 := hx.rows p.1 p.2 (mem_filter.1 hp).2
            rwa [hs.rpow_row, card_inter_eq] at h2
      _ ≤ ∑ _p : V × V, β := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          (Real.exp_pos _).le
      _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; ring
  -- a row and a fixed set
  have hfix : run K L (fun x => ∃ p : V × ι, b * t ^ 14 < ∑ z ∈ W p.2, adj (gr x) p.1 z) n x ≤
      Fintype.card V * Fintype.card ι * β := by
    have h1 := run_le_sum hK (L := L) (univ : Finset (V × ι))
      (fun p x => b * t ^ 14 < ∑ z ∈ W p.2, adj (gr x) p.1 z)
      (E := fun x => ∃ p : V × ι, b * t ^ 14 < ∑ z ∈ W p.2, adj (gr x) p.1 z)
      (fun x hx => by
        obtain ⟨p, h⟩ := hx
        exact ⟨p, mem_univ _, h⟩) n x
    refine h1.trans ?_
    calc _ ≤ ∑ _p : V × ι, β := by
          refine sum_le_sum fun p _ => ?_
          refine run_row hs hK H hl hl1 hε0 hε hM ha (by positivity)
            (stat_fixed hK H hl hε0 hε hN p.1 (W p.2)) ?_ hat n hb x ?_
          · have e1 : 2 * (lam * (k * (W p.2).card / Fintype.card V)) / (lam / 2) =
                4 * (k * (W p.2).card / Fintype.card V) := by field_simp; ring
            rw [e1]
            have hw0 : 0 ≤ w := by
              by_contra h
              have := (Nat.cast_nonneg (α := ℝ) _).trans (hw p.2)
              push Not at h
              nlinarith
            have h2 : (k : ℝ) * (W p.2).card / Fintype.card V ≤ w := by
              rw [div_le_iff₀ hN]
              calc (k : ℝ) * (W p.2).card ≤ k * (w * k) := by gcongr; exact hw p.2
                _ = w * (k * k) := by ring
                _ ≤ w * Fintype.card V := by gcongr
            calc 4 * ((k : ℝ) * (W p.2).card / Fintype.card V) ≤ 4 * w := by linarith
              _ ≤ a / 4 * t := by linarith
              _ ≤ _ := by gcongr
          · have h2 := hx.fixed p.1 p.2
            rwa [hs.rpow_row, ← sum_adj] at h2
      _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; ring
  have h1 := run_mono (L := L) hK (fun x hx => not_tests hs hx) n x
    (E := fun x => ¬Tests k b W (gr x))
  have h2 := run_or (L := L) hK (fun x => ∃ S T : Finset V, S.Nonempty ∧ S.card ≤ T.card ∧
      b * t ^ 18 * √(S.card * T.card) <
        |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)|)
    (fun x => (∃ p : V × V, p.1 ≠ p.2 ∧ b * t ^ 14 < ∑ z, adj (gr x) p.1 z * adj (gr x) p.2 z) ∨
      ∃ p : V × ι, b * t ^ 14 < ∑ z ∈ W p.2, adj (gr x) p.1 z) n x
  have h3 := run_or (L := L) hK (fun x => ∃ p : V × V, p.1 ≠ p.2 ∧
      b * t ^ 14 < ∑ z, adj (gr x) p.1 z * adj (gr x) p.2 z)
    (fun x => ∃ p : V × ι, b * t ^ 14 < ∑ z ∈ W p.2, adj (gr x) p.1 z) n x
  linarith

end Theorem

/-- Exponentially small terms are negligible. -/
lemma exp_negligible {c₀ : ℝ} (hc : 0 < c₀) (R p : ℕ) : ∃ T : ℝ, 1 ≤ T ∧ ∀ (t : ℝ) (k N : ℕ),
    Scale R t k N → T ≤ t → 10 * (N : ℝ) ^ p * Real.exp (-(c₀ * t ^ 8)) ≤ 1 ∧
      (N : ℝ) * Real.exp (-(c₀ * t ^ 8 / 2)) ≤ 1 / 2 := by
  obtain ⟨T, hT, h⟩ := log_le_scale ((p + 4) / c₀) R
  refine ⟨T, hT, fun t k N hs hTt => ?_⟩
  have hN := hs.N_pos
  have hN1 : (1 : ℝ) ≤ N := hs.one_le_k.trans hs.k_le_N
  have hl0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have h1 := h t k N hs hTt
  have h2 : t ≤ t ^ 8 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 8 := pow_le_pow_right₀ hs.one_le (by norm_num)
  have h3 : (p + 4) * Real.log (2 * N) ≤ c₀ * t ^ 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h1
    nlinarith
  have hexp : ∀ x : ℝ, Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg
  constructor
  · rw [hexp, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    calc 10 * (N : ℝ) ^ p ≤ (2 * N) ^ (p + 4) := by
          rw [mul_pow, pow_add 2 p 4, pow_add (N : ℝ) p 4]
          have e1 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
          have e2 : (1 : ℝ) ≤ N ^ 4 := one_le_pow₀ hN1
          have e3 : (0 : ℝ) ≤ N ^ p := by positivity
          calc 10 * (N : ℝ) ^ p ≤ (1 * 2 ^ 4) * (N ^ p * 1) := by linarith
            _ ≤ _ := by gcongr
      _ = Real.exp ((p + 4) * Real.log (2 * N)) := by
          rw [show ((p : ℝ) + 4) = ((p + 4 : ℕ) : ℝ) by push_cast; ring, Real.exp_natCast_mul,
            Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.2 h3
  · rw [hexp, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h4 : Real.log (2 * N) ≤ c₀ * t ^ 8 / 2 := by
      have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      nlinarith
    have h5 := Real.exp_le_exp.2 h4
    rw [Real.exp_log (by positivity)] at h5
    linarith

/-- **Smoothing.** Let a chain of graphs satisfy the rates (7.5) as long as it is in `L`, and suppose
that it can leave `L` only by failing the tests with the multiplier `a₀`. If the first graph passes the
tests with the multiplier `a'`, and if `n` is so large that `(1 - λ/2)^n a' ≤ a/4`, then outside a
negligible probability the graph at the time `n` passes the tests with the multiplier `a`. -/
theorem smoothing_engine {a ε₀ w : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀) {M₀ : ℕ} (hM : 1 ≤ M₀)
    (R Q J : ℕ) : ∃ T : ℝ, 1 ≤ T ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {Ω : Type} [Fintype Ω]
      {ι : Type} [Fintype ι] {K : Ω → Ω → ℝ} {gr : Ω → SimpleGraph V} {L : Ω → Prop}
      {W : ι → Finset V} {k : ℕ} {t lam : ℝ}, Scale R t k (Fintype.card V) → T ≤ t → Stoch K →
      Rates K gr L k lam (ε₀ / t ^ 6) M₀ → 0 < lam → lam ≤ 1 →
      (Fintype.card ι : ℝ) ≤ (Fintype.card V : ℝ) ^ J → (∀ i, ((W i).card : ℝ) ≤ w * k) →
      ∀ {a' a₀ : ℝ} (n : ℕ), 0 ≤ a' → a' + a ≤ a₀ → (∀ x, ¬L x → ¬Tests k a₀ W (gr x)) →
      (1 - lam / 2) ^ n * a' ≤ a / 4 → (n : ℝ) + 1 ≤ (Fintype.card V : ℝ) ^ J →
      ∀ x, Tests k a' W (gr x) →
        iter K (fun x => ¬Tests k a W (gr x)) n x ≤ ((Fintype.card V : ℝ) ^ Q)⁻¹ := by
  have hc : 0 < devConst a M₀ := by
    have : (0 : ℝ) < M₀ := by exact_mod_cast hM
    unfold devConst; positivity
  obtain ⟨T₁, hT₁, hneg⟩ := exp_negligible hc R (2 * J + 2 + Q)
  refine ⟨max T₁ (max a (max (64 / a) (max (16 * w / a) (max (2 * ε₀) (12 * ε₀ / a))))),
    hT₁.trans (le_max_left _ _), ?_⟩
  intro V _ _ Ω _ ι _ K gr L W k t lam hs hTt hK H hl hl1 hι hw a' a₀ n ha' ha₀ hL hn hnJ x hx
  simp only [max_le_iff] at hTt
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hTt
  obtain ⟨e1, e2⟩ := hneg t k _ hs g1
  have ht := hs.pos
  have h1t := hs.one_le
  have hN := hs.N_pos
  have hN1 : (1 : ℝ) ≤ Fintype.card V := hs.one_le_k.trans hs.k_le_N
  have ht6 : t ≤ t ^ 6 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 6 := pow_le_pow_right₀ h1t (by norm_num)
  have ht4 : t ≤ t ^ 4 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 4 := pow_le_pow_right₀ h1t (by norm_num)
  have hε0 : 0 ≤ ε₀ / t ^ 6 := by positivity
  have hε : ε₀ / t ^ 6 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hεa : 12 * (ε₀ / t ^ 6 * t ^ 20) ≤ a * t ^ 18 := by
    rw [div_le_iff₀ ha] at g6
    have h1 : 12 * (ε₀ / t ^ 6 * t ^ 20) = 12 * ε₀ * t ^ 14 := by field_simp
    rw [h1]
    calc 12 * ε₀ * t ^ 14 ≤ t * a * t ^ 14 := by gcongr
      _ ≤ t ^ 4 * a * t ^ 14 := by gcongr
      _ = _ := by ring
  rw [div_le_iff₀ ha] at g3 g4
  set β := Real.exp (-(devConst a M₀ * t ^ 8)) with hβ
  have hβ0 : 0 < β := Real.exp_pos _
  set N := (Fintype.card V : ℝ) with hNd
  have hrun : ∀ {b : ℝ} (i : ℕ), (1 - lam / 2) ^ i * a' + 3 / 4 * a ≤ b →
      run K L (fun x => ¬Tests k b W (gr x)) i x ≤ 10 * N ^ (J + 2) * β := by
    intro b i hb
    refine (run_tests hs hK H hl hl1 hε0 hε hM ha hεa g2 hw (by linarith) (by linarith) e2 ha' i hb x
      hx).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hβ0.le
    have h1 : N * Fintype.card ι ≤ N ^ 2 * N ^ J := by
      have : N * Fintype.card ι ≤ N * N ^ J := by gcongr
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      nlinarith
    have h2 : N ^ 2 ≤ N ^ 2 * N ^ J := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hN1)
    rw [pow_add]
    linarith
  have hexit : ∀ i ∈ range n, run K L (fun x => ¬L x) i x ≤ 10 * N ^ (J + 2) * β := by
    intro i _
    refine (run_mono hK hL i x).trans (hrun i ?_)
    have h1 : (1 - lam / 2) ^ i ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 : (1 - lam / 2) ^ i * a' ≤ a' := mul_le_of_le_one_left ha' h1
    linarith
  calc _ ≤ _ := iter_le_run hK L _ n x
    _ ≤ ∑ _i ∈ range n, 10 * N ^ (J + 2) * β + 10 * N ^ (J + 2) * β :=
        add_le_add (sum_le_sum hexit) (hrun n (by linarith))
    _ = (n + 1) * (10 * N ^ (J + 2) * β) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ N ^ J * (10 * N ^ (J + 2) * β) := by gcongr
    _ = (10 * N ^ (2 * J + 2 + Q) * β) * (N ^ Q)⁻¹ := by
        have : N ^ Q ≠ 0 := by positivity
        rw [show 2 * J + 2 + Q = J + (J + 2) + Q by ring, pow_add N (J + (J + 2)), pow_add N J (J + 2)]
        field_simp
    _ ≤ 1 * (N ^ Q)⁻¹ := by gcongr
    _ = _ := one_mul _

/-- The number of steps that is needed to forget the initial values. -/
lemma exists_steps {lam a a' : ℝ} (hl : 0 < lam) (hl1 : lam ≤ 1) (ha : 0 < a) (ha' : 0 < a') :
    ∃ n : ℕ, (1 - lam / 2) ^ n * a' ≤ a / 4 ∧ (n : ℝ) ≤ 8 * a' / (a * lam) + 1 := by
  refine ⟨⌈8 * a' / (a * lam)⌉₊, ?_, (Nat.ceil_lt_add_one (by positivity)).le⟩
  set n := ⌈8 * a' / (a * lam)⌉₊ with hn
  have h1 : 8 * a' / (a * lam) ≤ n := Nat.le_ceil _
  have h2 : (1 - lam / 2) ^ n ≤ Real.exp (-(n * (lam / 2))) := by
    calc (1 - lam / 2) ^ n ≤ Real.exp (-(lam / 2)) ^ n := by
          gcongr
          · linarith
          · linarith [Real.add_one_le_exp (-(lam / 2))]
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have h3 : 4 * a' / a ≤ n * (lam / 2) := by
    calc 4 * a' / a = 8 * a' / (a * lam) * (lam / 2) := by field_simp; ring
      _ ≤ _ := by gcongr
  have h4 : Real.exp (-(n * (lam / 2))) ≤ a / (4 * a') := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    linarith [Real.add_one_le_exp ((n : ℝ) * (lam / 2))]
  calc _ ≤ a / (4 * a') * a' := by gcongr; exact h2.trans h4
    _ = a / 4 := by field_simp

end StsV4.Host

namespace StsV4.Host
open Finset StsV4.Local StsV4.Local.Prescription

/-! ### Rooted alternating cycles -/

section Cycles

variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}

/-- The rotated sequence: its links are the free steps of the cycle. -/
def rot (c : Links V (m + 1)) : Links V (m + 1) := fun i => ((c i).2, (c (i + 1)).1)

/-- The sequence that starts at the `j`-th link. -/
def shift (j : Fin (m + 1)) (c : Links V (m + 1)) : Links V (m + 1) := fun i => c (i + j)

/-- **A rooted cycle** at `x` with the links `c i` and the free steps from `(c i).2` to
`(c (i+1)).1`, where the indices are cyclic. The prescription consists of the blocks at the links and
the free steps. -/
def cyc (x : V) (c : Links V (m + 1)) : Prescription V :=
  ⟨univ.image (linkBlock x c), univ.image (link (rot c))⟩

lemma rot_shift (j : Fin (m + 1)) (c : Links V (m + 1)) : rot (shift j c) = shift j (rot c) := by
  funext i
  simp only [rot, shift]
  rw [add_right_comm]

lemma rot_rot (c : Links V (m + 1)) : rot (rot c) = shift 1 c := rfl

lemma image_shift {β : Type} [DecidableEq β] (j : Fin (m + 1)) (f : Fin (m + 1) → β) :
    univ.image (fun i => f (i + j)) = univ.image f := by
  ext b
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨i - j, by rwa [sub_add_cancel]⟩⟩

lemma cyc_shift (x : V) (j : Fin (m + 1)) (c : Links V (m + 1)) : cyc x (shift j c) = cyc x c := by
  unfold cyc
  rw [rot_shift]
  congr 1
  · exact image_shift j (linkBlock x c)
  · exact image_shift j (link (rot c))

/-- The move of a rooted cycle is reversed by the rotated cycle. -/
lemma cyc_rot (x : V) (c : Links V (m + 1)) :
    cyc x (rot c) = ⟨univ.image (linkBlock x (rot c)), univ.image (link c)⟩ := by
  unfold cyc
  congr 1
  exact image_shift 1 (link c)

lemma rot_injective : Function.Injective (rot : Links V (m + 1) → Links V (m + 1)) := by
  intro c c' h
  funext i
  have h1 := congrFun h i
  have h2 := congrFun h (i - 1)
  simp only [rot, Prod.mk.injEq, sub_add_cancel] at h1 h2
  exact Prod.ext h2.2 h1.1

lemma isInj_shift {c : Links V (m + 1)} (j : Fin (m + 1)) (h : IsInj c) : IsInj (shift j c) := by
  rintro ⟨i, s⟩ ⟨i', s'⟩ e
  have h1 := h (a₁ := (i + j, s)) (a₂ := (i' + j, s')) e
  simp only [Prod.mk.injEq, add_left_inj] at h1
  exact Prod.ext h1.1 h1.2

lemma isInj_rot {c : Links V (m + 1)} (h : IsInj c) : IsInj (rot c) := by
  rintro ⟨i, s⟩ ⟨i', s'⟩ e
  cases s <;> cases s'
  · have h1 := h (a₁ := (i, true)) (a₂ := (i', true)) e
    simp only [Prod.mk.injEq, and_true] at h1
    rw [h1]
  · have h1 := h (a₁ := (i, true)) (a₂ := (i' + 1, false)) e
    simp at h1
  · have h1 := h (a₁ := (i + 1, false)) (a₂ := (i', true)) e
    simp at h1
  · have h1 := h (a₁ := (i + 1, false)) (a₂ := (i' + 1, false)) e
    simp only [Prod.mk.injEq, add_left_inj, and_true] at h1
    rw [h1]

lemma fresh_rot {X : Finset V} {c : Links V (m + 1)} (h : Fresh X c) : Fresh X (rot c) :=
  fun i => ⟨(h i).2, (h (i + 1)).1⟩

lemma fresh_shift {X : Finset V} {c : Links V (m + 1)} (j : Fin (m + 1)) (h : Fresh X c) :
    Fresh X (shift j c) := fun i => h (i + j)

lemma link_not_diag {c : Links V (m + 1)} (h : IsInj c) (i : Fin (m + 1)) : ¬(link c i).IsDiag := by
  simpa [link] using h.fst_ne_snd i i

lemma cyc_proper {x : V} {c : Links V (m + 1)} (h : IsInj c) (hX : Fresh {x} c) :
    (cyc x c).Proper := by
  constructor
  · intro B hB
    obtain ⟨i, -, rfl⟩ := mem_image.1 hB
    have h1 := hX i
    simp only [mem_singleton] at h1
    exact card_triple (Ne.symm h1.1) (Ne.symm h1.2) (h.fst_ne_snd i i)
  · intro e he
    obtain ⟨i, -, rfl⟩ := mem_image.1 he
    exact link_not_diag (isInj_rot h) i

lemma mem_pairs_cyc {x : V} {c : Links V (m + 1)} (h : IsInj c) (hX : Fresh {x} c) (e : Sym2 V) :
    e ∈ (cyc x c).pairs ↔ (∃ i, e = s(x, (c i).1)) ∨ (∃ i, e = s(x, (c i).2)) ∨
      (∃ i, e = link c i) ∨ ∃ i, e = link (rot c) i := by
  have h1 : ∀ i, pairsOf (linkBlock x c i) = {s(x, (c i).1), s(x, (c i).2), link c i} := fun i => by
    have h2 := hX i
    simp only [mem_singleton] at h2
    exact pairsOf_triple (Ne.symm h2.1) (Ne.symm h2.2) (h.fst_ne_snd i i)
  rw [mem_pairs]
  simp only [blockPairs, cyc, mem_biUnion, mem_image, mem_univ, true_and, exists_exists_eq_and, h1,
    mem_insert, mem_singleton, exists_or, eq_comm (b := e)]
  tauto

lemma sum_shift {β : Type} [AddCommMonoid β] (f : Fin (m + 1) → β) (j : Fin (m + 1)) :
    ∑ i, f (i + j) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight j) f

lemma fdeg_links {c : Links V (m + 1)} (h : IsInj c) (B : Finset (Finset V)) (v : V) :
    (⟨B, univ.image (link c)⟩ : Prescription V).fdeg v =
      ∑ i, (if v = (c i).1 then 1 else 0) + ∑ i, if v = (c i).2 then 1 else 0 := by
  rw [fdeg, card_filter, sum_image fun i _ j _ e => h.link_injective e, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => IsPath.ite_mem_pair (h.fst_ne_snd i i) v

/-- **The move of a rooted cycle** exchanges links and free steps: it preserves the used pairs, the
numbers of blocks and free pairs, and all degrees. -/
theorem cyc_swap {x : V} {c : Links V (m + 1)} (h : IsInj c) (hX : Fresh {x} c) :
    SwapEquiv (cyc x c) (cyc x (rot c)) where
  proper := cyc_proper h hX
  proper' := cyc_proper (isInj_rot h) (fresh_rot hX)
  pairs_eq := by
    ext e
    rw [mem_pairs_cyc h hX, mem_pairs_cyc (isInj_rot h) (fresh_rot hX)]
    have h1 : (∃ i, e = s(x, (rot c i).2)) ↔ ∃ i, e = s(x, (c i).1) :=
      ⟨fun ⟨i, h⟩ => ⟨i + 1, h⟩, fun ⟨i, h⟩ => ⟨i - 1, by simpa [rot] using h⟩⟩
    have h2 : (∃ i, e = link (rot (rot c)) i) ↔ ∃ i, e = link c i :=
      ⟨fun ⟨i, h⟩ => ⟨i + 1, h⟩, fun ⟨i, h⟩ => ⟨i - 1, by simpa [rot_rot, shift, link] using h⟩⟩
    have h3 : (∃ i, e = s(x, (rot c i).1)) ↔ ∃ i, e = s(x, (c i).2) := Iff.rfl
    rw [h1, h2, h3]
    tauto
  blocks_eq := by
    simp only [cyc]
    rw [card_image_of_injective _ (linkBlock_injective h hX (mem_singleton_self x)),
      card_image_of_injective _ (linkBlock_injective (isInj_rot h) (fresh_rot hX)
        (mem_singleton_self x))]
  free_eq := by
    rw [cyc_rot]
    simp only [cyc]
    rw [card_image_of_injective _ h.link_injective,
      card_image_of_injective _ (isInj_rot h).link_injective]
  fdeg_eq v := by
    rw [cyc_rot, cyc, fdeg_links (isInj_rot h), fdeg_links h]
    have h1 : ∑ i, (if v = (rot c i).2 then 1 else 0) = ∑ i, if v = (c i).1 then 1 else 0 :=
      sum_shift (fun i => if v = (c i).1 then 1 else 0) 1
    rw [h1, add_comm]
    rfl

variable {F : SimpleGraph V} {d : V → ℕ} {P : Finset (Finset V)}

/-- The rooted cycle `(x, c)` occurs in the packing `P`. -/
def Occurs (F : SimpleGraph V) (P : Finset (Finset V)) (x : V) (c : Links V (m + 1)) : Prop :=
  IsInj c ∧ Fresh {x} c ∧ Holds F P (cyc x c)

lemma occurs_shift {x : V} {c : Links V (m + 1)} (j : Fin (m + 1)) (h : Occurs F P x c) :
    Occurs F P x (shift j c) :=
  ⟨isInj_shift j h.1, fresh_shift j h.2.1, by rw [cyc_shift]; exact h.2.2⟩

/-- The packings in `Ω(F, d)`, as a type. -/
abbrev HostState (F : SimpleGraph V) (d : V → ℕ) : Type := {P // P ∈ host F d}

open Classical in
/-- **The moves of the rooted alternating cycles** on `Ω(F, d)`. -/
noncomputable def cycleMoves (F : SimpleGraph V) (d : V → ℕ) (m : ℕ) :
    Moves (HostState F d) (V × Links V (m + 1)) where
  valid P ω := Occurs F P.1 ω.1 ω.2
  act P ω := if h : Occurs F P.1 ω.1 ω.2 then
    ⟨swapBlocks (cyc ω.1 ω.2) (cyc ω.1 (rot ω.2)) P.1,
      (swap_mem_host (cyc_swap h.1 h.2.1) P.2 h.2.2).1⟩ else P
  inv ω := (ω.1, rot ω.2)
  inv_inj := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (rot_injective h.2)
  valid_inv P ω h := by
    rw [dite_eq_left h]
    exact ⟨isInj_rot h.1, fresh_rot h.2.1, (swap_mem_host (cyc_swap h.1 h.2.1) P.2 h.2.2).2⟩
  act_inv P ω h := by
    have h' : Occurs F (swapBlocks (cyc ω.1 ω.2) (cyc ω.1 (rot ω.2)) P.1) ω.1 (rot ω.2) :=
      ⟨isInj_rot h.1, fresh_rot h.2.1, (swap_mem_host (cyc_swap h.1 h.2.1) P.2 h.2.2).2⟩
    refine Subtype.ext ?_
    simp only [dite_eq_left h, dite_eq_left h', rot_rot, cyc_shift]
    exact swapBlocks_swapBlocks (cyc_swap h.1 h.2.1) (mem_host.1 P.2).1 h.2.2

/-- The free leave of a state. -/
def leaveOf (P : HostState F d) : SimpleGraph V := freeLeave F P.1

/-- The free leave after a move: the free steps of the cycle disappear and its links appear. -/
lemma adj_act (P : HostState F d) {ω : V × Links V (m + 1)} (h : (cycleMoves F d m).valid P ω)
    (u v : V) : (leaveOf ((cycleMoves F d m).act P ω)).Adj u v ↔
      ((leaveOf P).Adj u v ∧ ¬∃ i, link (rot ω.2) i = s(u, v)) ∨ ∃ i, link ω.2 i = s(u, v) := by
  have h0 : Occurs F P.1 ω.1 ω.2 := h
  have hp := mem_host.1 P.2
  have h1 := freeLeave_swap_adj_iff (cyc_swap h0.1 h0.2.1) hp.1 h0.2.2
    (((cyc_swap h0.1 h0.2.1).compatible_iff F).1 (h0.2.2.compatible hp.1 hp.2.1)) u v
  have h2 : ((cycleMoves F d m).act P ω).1 = swapBlocks (cyc ω.1 ω.2) (cyc ω.1 (rot ω.2)) P.1 := by
    unfold cycleMoves
    simp only [dite_eq_left h0]
  rw [leaveOf, h2, h1, cyc_rot]
  simp only [cyc, mem_image, mem_univ, true_and]
  rfl

/-- The free steps of an occurring cycle are free, and its links are not. -/
lemma step_adj (P : HostState F d) {ω : V × Links V (m + 1)} (h : (cycleMoves F d m).valid P ω)
    {u v : V} {i : Fin (m + 1)} (hi : link (rot ω.2) i = s(u, v)) : (leaveOf P).Adj u v := by
  have h0 : Occurs F P.1 ω.1 ω.2 := h
  exact h0.2.2.2 s(u, v) (by rw [← hi]; exact mem_image_of_mem _ (mem_univ i))

lemma link_not_adj (P : HostState F d) {ω : V × Links V (m + 1)} (h : (cycleMoves F d m).valid P ω)
    {u v : V} {i : Fin (m + 1)} (hi : link ω.2 i = s(u, v)) : ¬(leaveOf P).Adj u v := by
  have h0 : Occurs F P.1 ω.1 ω.2 := h
  intro h1
  have h2 : linkBlock ω.1 ω.2 i ∈ P.1 := h0.2.2.1 (mem_image_of_mem _ (mem_univ i))
  have h3 : ∀ w ∈ link ω.2 i, w ∈ linkBlock ω.1 ω.2 i := fun w hw => by
    simp only [linkBlock, mem_insert, mem_singleton]
    exact Or.inr (Sym2.mem_iff.1 hw)
  exact h1.1.2 _ h2 ⟨h3 u (by rw [hi]; simp), h3 v (by rw [hi]; simp)⟩

/-- Graphs that differ only on a set `E` of pairs differ in at most `2 |E|` ordered pairs. -/
lemma change_card {A B : SimpleGraph V} {E : Finset (Sym2 V)}
    (h : ∀ u v, s(u, v) ∉ E → (B.Adj u v ↔ A.Adj u v)) :
    ∑ u, ∑ v, |adj B u v - adj A u v| ≤ 2 * E.card := by
  classical
  have h1 : ∀ u v, |adj B u v - adj A u v| ≤ ∑ e ∈ E, if s(u, v) = e then 1 else 0 := by
    intro u v
    rw [sum_ite_eq]
    by_cases huv : s(u, v) ∈ E
    · rw [ite_eq_left huv, abs_le]
      constructor <;> linarith [adj_nonneg B u v, adj_le_one B u v, adj_nonneg A u v,
        adj_le_one A u v]
    · rw [ite_eq_right huv]
      by_cases h3 : A.Adj u v
      · rw [adj_of h3, adj_of ((h u v huv).2 h3)]; simp
      · rw [adj_of_not h3, adj_of_not fun h4 => h3 ((h u v huv).1 h4)]; simp
  refine (sum_le_sum fun u _ => sum_le_sum fun v _ => h1 u v).trans ?_
  have h2 : ∀ e : Sym2 V, ∑ u, ∑ v, (if s(u, v) = e then (1 : ℝ) else 0) ≤ 2 := by
    intro e
    induction e with | _ a b =>
    have h3 : ∀ u v, (if s(u, v) = s(a, b) then (1 : ℝ) else 0) ≤
        (if u = a then 1 else 0) * (if v = b then 1 else 0) +
          (if u = b then 1 else 0) * (if v = a then 1 else 0) := by
      intro u v
      by_cases h4 : s(u, v) = s(a, b)
      · rw [ite_eq_left h4]
        rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have : (0 : ℝ) ≤ (if u = v then 1 else 0) * (if v = u then 1 else 0) := by positivity
          simp only [ite_true, mul_one]
          linarith
        · have : (0 : ℝ) ≤ (if u = v then 1 else 0) * (if v = u then 1 else 0) := by positivity
          simp only [ite_true, mul_one]
          linarith
      · rw [ite_eq_right h4]; positivity
    refine (sum_le_sum fun u _ => sum_le_sum fun v _ => h3 u v).trans ?_
    simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true, mul_one]
    norm_num
  calc _ = ∑ e ∈ E, ∑ u, ∑ v, (if s(u, v) = e then (1 : ℝ) else 0) :=
        (sum_congr rfl fun u _ => sum_comm).trans sum_comm
    _ ≤ ∑ _e ∈ E, 2 := sum_le_sum fun e _ => h2 e
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- One move changes at most `4 (m + 1)` ordered pairs. -/
lemma change_le (P : HostState F d) {ω : V × Links V (m + 1)} (h : (cycleMoves F d m).valid P ω) :
    ∑ u, ∑ v, |adj (leaveOf ((cycleMoves F d m).act P ω)) u v - adj (leaveOf P) u v| ≤
      ((4 * (m + 1) : ℕ) : ℝ) := by
  classical
  refine (change_card (E := univ.image (link (rot ω.2)) ∪ univ.image (link ω.2))
    fun u v huv => ?_).trans ?_
  · simp only [mem_union, mem_image, mem_univ, true_and, not_or] at huv
    rw [adj_act P h]
    simp only [huv.1, huv.2, not_false_iff, and_true, or_false]
  · have h1 : (univ.image (link (rot ω.2))).card ≤ m + 1 := card_image_le.trans (by simp)
    have h2 : (univ.image (link ω.2)).card ≤ m + 1 := card_image_le.trans (by simp)
    have h3 := card_union_le (univ.image (link (rot ω.2))) (univ.image (link ω.2))
    exact_mod_cast (by omega :
      2 * (univ.image (link (rot ω.2)) ∪ univ.image (link ω.2)).card ≤ 4 * (m + 1))

end Cycles

end StsV4.Host

namespace StsV4.Host
open Finset StsV4.Local StsV4.Local.Prescription

/-! ### The number of rooted cycles through a pair -/

section CycleCounts

variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {F : SimpleGraph V} {d : V → ℕ}
  {P : Finset (Finset V)}

open Classical in
/-- The indicator of an occurring rooted cycle. -/
noncomputable def occ (F : SimpleGraph V) (P : Finset (Finset V)) (x : V) (c : Links V (m + 1)) : ℝ :=
  if Occurs F P x c then 1 else 0

open Classical in
/-- The indicator of the block `{x, u, v}`. -/
noncomputable def blk (P : Finset (Finset V)) (x u v : V) : ℝ := if {x, u, v} ∈ P then 1 else 0

lemma occ_nonneg (x : V) (c : Links V (m + 1)) : 0 ≤ occ F P x c := by
  unfold occ; split_ifs <;> norm_num

lemma blk_of {x u v : V} (h : ({x, u, v} : Finset V) ∈ P) : blk P x u v = 1 := by simp [blk, h]

lemma blk_of_not {x u v : V} (h : ({x, u, v} : Finset V) ∉ P) : blk P x u v = 0 := by simp [blk, h]

lemma blk_nonneg (x u v : V) : 0 ≤ blk P x u v := by unfold blk; split_ifs <;> norm_num

lemma blk_symm (x u v : V) : blk P x u v = blk P x v u := by
  simp only [blk, pair_comm u v]

lemma sum_blk_le (hP : IsPacking P) (x u : V) : ∑ v, blk P x u v ≤ 1 := by
  refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) (sum_link_le_one hP (x := x) (X := ∅) u)
  by_cases h : ({x, u, v} : Finset V) ∈ P
  · rw [blk_of h]; simp [linkMatrix, h]
  · rw [blk_of_not h]; simp [linkMatrix, h]

lemma blk_uniq (hP : IsPacking P) {x u v v' : V} (h : ({x, u, v} : Finset V) ∈ P)
    (h' : ({x, u, v'} : Finset V) ∈ P) : v = v' :=
  linkMatrix_unique hP (x := x) (X := ∅) (link_ne_zero.2 ⟨h, by simp, by simp⟩)
    (link_ne_zero.2 ⟨h', by simp, by simp⟩)

/-- The number of open chains at `x` from `a` to `b` with `n` links that avoid `X`. -/
noncomputable def chains (F : SimpleGraph V) (P : Finset (Finset V)) (n : ℕ) (X : Finset V)
    (x a b : V) : ℝ := sumInj X fun c : Links V n => ind F P (chain x a b c ∅)

lemma chains_nonneg (n : ℕ) (X : Finset V) (x a b : V) : 0 ≤ chains F P n X x a b :=
  sum_nonneg fun _ _ => ind_nonneg _ _ _

/-- A rooted cycle is its first link together with an open chain. -/
lemma cyc_cons (x p q : V) (c : Links V m) :
    cyc x (Fin.cons (p, q) c : Links V (m + 1)) = block {x, p, q} ∪ chain x q p c ∅ := by
  have h1 : ∀ i, link (rot (Fin.cons (p, q) c : Links V (m + 1))) i = step q p c i := by
    intro i
    have e1 : ((Fin.cons (p, q) c : Links V (m + 1)) i).2 = stepL q c i := by
      refine Fin.cases rfl (fun j => rfl) i
    have e2 : ((Fin.cons (p, q) c : Links V (m + 1)) (i + 1)).1 = stepR p c i := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.last_add_one, stepR_last]; rfl
      · rw [Fin.coeSucc_eq_succ, stepR_castSucc]; rfl
    rw [link, step, ← e1, ← e2]; rfl
  ext z
  · simp only [cyc, chain, blocks_union, blocks_block, mem_union, mem_singleton, mem_image, mem_univ,
      true_and, Fin.exists_fin_succ]
    refine or_congr eq_comm Iff.rfl
  · simp only [cyc, chain, free_union, free_block, empty_union, mem_image, mem_univ, true_and, h1,
      compl_empty]

open Classical in
lemma occ_cons (x p q : V) (c : Links V m) (hP : IsPacking P) :
    occ F P x (Fin.cons (p, q) c : Links V (m + 1)) = blk P x p q *
      if Fresh {x, p, q} c ∧ IsInj c then ind F P (chain x q p c ∅) else 0 := by
  by_cases hb : ({x, p, q} : Finset V) ∈ P
  · obtain ⟨h1, h2, h3⟩ := ne_of_card_triple (hP.1 _ hb)
    have h4 : Occurs F P x (Fin.cons (p, q) c : Links V (m + 1)) ↔
        (Fresh {x, p, q} c ∧ IsInj c) ∧ Holds F P (chain x q p c ∅) := by
      rw [Occurs, cyc_cons, holds_union, holds_block, isInj_cons]
      simp only [Fresh, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, mem_insert, mem_singleton,
        not_or]
      constructor
      · rintro ⟨⟨-, h5, h6⟩, ⟨-, h7⟩, -, h8⟩
        exact ⟨⟨fun i => ⟨⟨(h7 i).1, (h5 i).1, (h5 i).2.2.1⟩, (h7 i).2, (h5 i).2.1, (h5 i).2.2.2⟩,
          h6⟩, h8⟩
      · rintro ⟨⟨h5, h6⟩, h8⟩
        exact ⟨⟨h3, fun i => ⟨(h5 i).1.2.1, (h5 i).2.2.1, (h5 i).1.2.2, (h5 i).2.2.2⟩, h6⟩,
          ⟨⟨h1.symm, h2.symm⟩, fun i => ⟨(h5 i).1.1, (h5 i).2.1⟩⟩, hb, h8⟩
    rw [blk_of hb, one_mul, occ]
    by_cases h5 : Fresh {x, p, q} c ∧ IsInj c <;> by_cases h6 : Holds F P (chain x q p c ∅)
    · rw [ite_eq_left (h4.2 ⟨h5, h6⟩), ite_eq_left h5, ind_of_holds h6]
    · rw [ite_eq_right fun h => h6 (h4.1 h).2, ite_eq_left h5, ind_of_not_holds h6]
    · rw [ite_eq_right fun h => h5 (h4.1 h).1, ite_eq_right h5]
    · rw [ite_eq_right fun h => h5 (h4.1 h).1, ite_eq_right h5]
  · rw [blk_of_not hb, zero_mul, occ, ite_eq_right]
    intro h
    have h1 := h.2.2
    rw [cyc_cons, holds_union, holds_block] at h1
    exact hb h1.1

/-- The number of rooted cycles with a given first link. -/
lemma sum_occ_cons (hP : IsPacking P) (x p q : V) :
    ∑ c : Links V m, occ F P x (Fin.cons (p, q) c : Links V (m + 1)) =
      blk P x p q * chains F P m {x, p, q} x q p := by
  classical
  simp only [occ_cons _ _ _ _ hP, ← mul_sum]
  rw [chains, sumInj, sum_filter]

lemma sum_occ_shift (x : V) (j : Fin (m + 1)) (f : Links V (m + 1) → ℝ) :
    ∑ c, occ F P x c * f (shift j c) = ∑ c, occ F P x c * f c := by
  have h1 : ∀ (i j : Fin (m + 1)) (c : Links V (m + 1)), shift i (shift j c) = shift (i + j) c := by
    intro i j c
    funext l
    simp only [shift, add_assoc]
  have h0 : ∀ c : Links V (m + 1), shift 0 c = c := fun c => by funext l; simp [shift]
  let e : Links V (m + 1) ≃ Links V (m + 1) :=
    ⟨shift j, shift (-j), fun c => by rw [h1, neg_add_cancel, h0], fun c => by
      rw [h1, add_neg_cancel, h0]⟩
  rw [← Equiv.sum_comp e fun c => occ F P x c * f c]
  refine sum_congr rfl fun c _ => ?_
  have h2 : occ F P x (shift j c) = occ F P x c := by
    unfold occ
    by_cases h : Occurs F P x c
    · rw [ite_eq_left h, ite_eq_left (occurs_shift j h)]
    · rw [ite_eq_right h, ite_eq_right]
      intro h3
      have h4 := occurs_shift (-j) h3
      rw [h1, neg_add_cancel, h0] at h4
      exact h h4
  change _ = occ F P x (shift j c) * f (shift j c)
  rw [h2]

open Classical in
/-- By rotation, every position of a pair on a cycle is equally likely. -/
lemma sum_occ_exists (x : V) (g : Links V (m + 1) → Links V (m + 1))
    (hg : ∀ j c, g (shift j c) = shift j (g c)) (hi : ∀ c, IsInj c → IsInj (g c)) (e : Sym2 V) :
    ∑ c, occ F P x c * (if ∃ i, link (g c) i = e then 1 else 0) =
      (m + 1) * ∑ c, occ F P x c * (if link (g c) 0 = e then 1 else 0) := by
  have h1 : ∀ c, occ F P x c * (if ∃ i, link (g c) i = e then (1 : ℝ) else 0) =
      ∑ i, occ F P x c * (if link (g c) i = e then 1 else 0) := by
    intro c
    by_cases hc : Occurs F P x c
    · rw [← mul_sum]
      congr 1
      by_cases h : ∃ i, link (g c) i = e
      · obtain ⟨i, hi'⟩ := h
        rw [ite_eq_left ⟨i, hi'⟩, sum_eq_single i, ite_eq_left hi']
        · intro j _ hj
          exact ite_eq_right fun h2 => hj ((hi c hc.1).link_injective (h2.trans hi'.symm))
        · exact fun h2 => absurd (mem_univ i) h2
      · rw [ite_eq_right h]
        push Not at h
        exact (sum_eq_zero fun i _ => ite_eq_right (h i)).symm
    · simp [occ, hc]
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ i : Fin (m + 1), ∑ c, occ F P x c * (if link (g c) i = e then (1 : ℝ) else 0) =
      ∑ c, occ F P x c * (if link (g c) 0 = e then 1 else 0) := by
    intro i
    rw [← sum_occ_shift x i fun c => if link (g c) 0 = e then (1 : ℝ) else 0]
    refine sum_congr rfl fun c _ => ?_
    have h3 : link (g (shift i c)) 0 = link (g c) i := by
      rw [hg]; simp only [link, shift, zero_add]
    rw [h3]
  rw [sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

lemma sum_pair_eq {u v : V} (huv : u ≠ v) (f : V → V → ℝ) :
    ∑ p, ∑ q, f p q * (if s(p, q) = s(u, v) then 1 else 0) = f u v + f v u := by
  have h1 : ∀ p q, f p q * (if s(p, q) = s(u, v) then 1 else 0) =
      (if p = u then (if q = v then f p q else 0) else 0) +
        if p = v then (if q = u then f p q else 0) else 0 := by
    intro p q
    by_cases h : s(p, q) = s(u, v)
    · rw [ite_eq_left h, mul_one]
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [huv]
      · simp [huv.symm]
    · rw [ite_eq_right h, mul_zero]
      rw [Sym2.eq_iff, not_or, not_and, not_and] at h
      by_cases hp : p = u
      · rw [ite_eq_left hp, ite_eq_right (h.1 hp), ite_eq_right (fun e => huv (hp.symm.trans e))]
        simp
      · rw [ite_eq_right hp]
        by_cases hp' : p = v
        · rw [ite_eq_left hp', ite_eq_right (h.2 hp')]; simp
        · rw [ite_eq_right hp']; simp
  simp only [h1, sum_add_distrib]
  congr 1
  · rw [sum_eq_single u, sum_eq_single v] <;> simp +contextual
  · rw [sum_eq_single v, sum_eq_single u] <;> simp +contextual

open Classical in
/-- **The rooted cycles with the link `uv`.** -/
theorem count_link (hP : IsPacking P) {u v : V} (huv : u ≠ v) :
    ∑ x, ∑ c : Links V (m + 1), occ F P x c * (if ∃ i, link c i = s(u, v) then 1 else 0) =
      (m + 1) * ∑ x, blk P x u v *
        (chains F P m {x, u, v} x v u + chains F P m {x, v, u} x u v) := by
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_occ_exists x (fun c => c) (fun _ _ => rfl) (fun _ h => h), sum_links_cons]
  congr 1
  have h1 : ∀ p q, ∑ c : Links V m, occ F P x (Fin.cons (p, q) c : Links V (m + 1)) *
      (if link (Fin.cons (p, q) c : Links V (m + 1)) 0 = s(u, v) then (1 : ℝ) else 0) =
      (blk P x p q * chains F P m {x, p, q} x q p) * (if s(p, q) = s(u, v) then 1 else 0) := by
    intro p q
    rw [← sum_occ_cons hP, sum_mul]
    rfl
  simp only [h1]
  rw [sum_pair_eq huv, blk_symm x v u]
  ring

open Classical in
/-- **The rooted cycles with the free step `uv`.** -/
theorem count_step (hP : IsPacking P) {u v : V} (huv : (freeLeave F P).Adj u v) :
    ∑ x, ∑ c : Links V (m + 1 + 1), occ F P x c *
        (if ∃ i, link (rot c) i = s(u, v) then 1 else 0) =
      ((m + 1 : ℕ) + 1) * ∑ x, ∑ p, ∑ q, (blk P x u p * blk P x v q *
          chains F P m {q, v, x, p, u} x q p +
        blk P x v p * blk P x u q * chains F P m {q, u, x, p, v} x q p) := by
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_occ_exists x rot rot_shift (fun _ h => isInj_rot h), sum_links_cons]
  congr 1
  have key : ∀ p p' r r', (freeLeave F P).Adj p r →
      ∑ c : Links V m, occ F P x (Fin.cons (p', p) (Fin.cons (r, r') c : Links V (m + 1)) :
        Links V (m + 1 + 1)) =
      blk P x p p' * blk P x r r' * chains F P m {r', r, x, p', p} x r' p' := by
    intro p p' r r' hpr
    simp only [occ_cons _ _ _ _ hP, ← mul_sum, blk_symm x p p']
    by_cases hb : ({x, p', p} : Finset V) ∈ P
    swap
    · rw [blk_of_not hb]; ring
    rw [mul_assoc]
    congr 1
    by_cases hb' : ({x, r, r'} : Finset V) ∈ P
    · obtain ⟨h1, h2, h3⟩ := ne_of_card_triple (hP.1 _ hb)
      obtain ⟨h4, h5, h6⟩ := ne_of_card_triple (hP.1 _ hb')
      have hno : ∀ b ∈ P, ¬(p ∈ b ∧ r ∈ b) := hpr.1.2
      have h7 : r ≠ p' := fun e => hno _ hb ⟨by simp, by simp [e]⟩
      have h8 : r' ≠ p := fun e => hno _ hb' ⟨by simp [e], by simp⟩
      have h9 : r' ≠ p' := fun e => by
        have h10 := hP.eq_of_mem hb hb' h1 (by simp) (by simp) (by simp) (by simp [e])
        exact hno _ hb ⟨by simp, by rw [h10]; simp⟩
      have h10 : r ≠ p := hpr.ne'
      rw [blk_of hb', one_mul, chains, sumInj, sum_filter]
      refine sum_congr rfl fun c _ => ?_
      have h11 : (Fresh {x, p', p} (Fin.cons (r, r') c : Links V (m + 1)) ∧
          IsInj (Fin.cons (r, r') c : Links V (m + 1))) ↔ Fresh {r', r, x, p', p} c ∧ IsInj c := by
        rw [isInj_cons]
        simp only [Fresh, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, mem_insert, mem_singleton,
          not_or]
        constructor
        · rintro ⟨⟨-, h12⟩, -, h13, h14⟩
          exact ⟨fun i => ⟨⟨(h13 i).2.2.1, (h13 i).1, (h12 i).1⟩, (h13 i).2.2.2, (h13 i).2.1,
            (h12 i).2⟩, h14⟩
        · rintro ⟨h12, h14⟩
          exact ⟨⟨⟨⟨h4.symm, h7, h10⟩, h5.symm, h9, h8⟩, fun i => ⟨(h12 i).1.2.2, (h12 i).2.2.2⟩⟩, h6,
            fun i => ⟨(h12 i).1.2.1, (h12 i).2.2.1, (h12 i).1.1, (h12 i).2.1⟩, h14⟩
      by_cases h12 : Fresh {r', r, x, p', p} c ∧ IsInj c
      · rw [ite_eq_left h12, ite_eq_left (h11.2 h12), chain_cons, ind_union, ind_union,
          ind_of_holds (holds_block.2 hb')]
        have h13 : firstStep p r (∅ : Finset (Fin (m + 1 + 1))) = pair s(p, r) := by simp [firstStep]
        have h14 : tailSet (∅ : Finset (Fin (m + 1 + 1))) = ∅ := by simp [tailSet]
        rw [h13, h14, ind_of_holds (holds_pair.2 hpr), one_mul, one_mul]
      · rw [ite_eq_right h12, ite_eq_right fun h => h12 (h11.1 h)]
    · rw [blk_of_not hb', zero_mul]
      refine sum_eq_zero fun c _ => ?_
      split_ifs
      · rw [chain_cons, ind_union, ind_union, ind_of_not_holds fun h => hb' (holds_block.1 h)]; ring
      · rfl
  have h1 : ∀ p' p, ∑ c : Links V (m + 1), occ F P x (Fin.cons (p', p) c : Links V (m + 1 + 1)) *
      (if link (rot (Fin.cons (p', p) c : Links V (m + 1 + 1))) 0 = s(u, v) then (1 : ℝ) else 0) =
      ∑ r', ∑ r, (∑ c : Links V m, occ F P x (Fin.cons (p', p) (Fin.cons (r, r') c :
        Links V (m + 1)) : Links V (m + 1 + 1))) * (if s(p, r) = s(u, v) then 1 else 0) := by
    intro p' p
    rw [sum_links_cons, sum_comm]
    refine sum_congr rfl fun r' _ => sum_congr rfl fun r _ => ?_
    rw [sum_mul]
    rfl
  simp only [h1]
  refine sum_congr rfl fun p' _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r' _ => ?_
  rw [sum_pair_eq huv.ne fun p r => ∑ c : Links V m, occ F P x (Fin.cons (p', p) (Fin.cons (r, r') c :
        Links V (m + 1)) : Links V (m + 1 + 1)), key _ _ _ _ huv, key _ _ _ _ huv.symm]

end CycleCounts

end StsV4.Host

namespace StsV4.Host
open Finset StsV4.Local StsV4.Local.Prescription

section Perturb

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The tests are stable under a bounded number of changes. -/
lemma Tests.perturb {ι : Type} {W : ι → Finset V} {k R : ℕ} {t a δ M : ℝ}
    (hs : Scale R t k (Fintype.card V)) {A B : SimpleGraph V} (h : Tests k a W A)
    (hM : ∑ u, ∑ v, |adj B u v - adj A u v| ≤ M) (hδ : M ≤ δ * t ^ 14) : Tests k (a + δ) W B := by
  have ht := hs.pos
  have hM0 : 0 ≤ M := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _).trans hM
  have hδ0 : 0 ≤ δ := by
    by_contra hn
    push Not at hn
    have : δ * t ^ 14 < 0 := mul_neg_of_neg_of_pos hn (by positivity)
    linarith
  have hrow : ∀ u, ∑ v, |adj B u v - adj A u v| ≤ M := fun u =>
    (single_le_sum (f := fun u => ∑ v, |adj B u v - adj A u v|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ u)).trans hM
  refine ⟨fun S T => ?_, fun u v huv => ?_, fun u i => ?_⟩
  · have h1 := h.rect S T
    rw [hs.rpow_rect] at h1 ⊢
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [edgesIn]
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp [edgesIn]
    have h2 : |edgesIn B S T - edgesIn A S T| ≤ M := by
      unfold edgesIn
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hM)
      calc _ ≤ ∑ u ∈ S, ∑ v, |adj B u v - adj A u v| := by
            refine sum_le_sum fun u _ => ?_
            rw [← sum_sub_distrib]
            exact (abs_sum_le_sum_abs _ _).trans
              (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
            sum_nonneg fun _ _ => abs_nonneg _
    have h3 : 1 ≤ √((S.card : ℝ) * T.card) := by
      refine Real.one_le_sqrt.2 ?_
      have h4 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      have h5 : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
      nlinarith
    have h4 : δ * t ^ 14 ≤ δ * t ^ 18 * √((S.card : ℝ) * T.card) := by
      calc δ * t ^ 14 ≤ δ * t ^ 18 * 1 := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.one_le (by norm_num)) hδ0
        _ ≤ _ := by gcongr
    have h5 : edgesIn B S T - k / Fintype.card V * (S.card * T.card) =
        (edgesIn B S T - edgesIn A S T) +
          (edgesIn A S T - k / Fintype.card V * (S.card * T.card)) := by ring
    rw [h5]
    refine (abs_add_le _ _).trans ?_
    linarith
  · have h1 := h.rows u v huv
    rw [hs.rpow_row, card_inter_eq] at h1 ⊢
    have h2 : ∑ z, adj B u z * adj B v z ≤ ∑ z, adj A u z * adj A v z + M := by
      have h3 : ∑ z, (adj B u z * adj B v z - adj A u z * adj A v z) ≤ M := by
        calc _ ≤ ∑ z, (|adj B u z - adj A u z| + |adj B v z - adj A v z|) :=
              sum_le_sum fun z _ => (le_abs_self _).trans (abs_mul_change A B u v z)
          _ ≤ M := by
              rw [sum_add_distrib]
              have h4 := sum_le_sum_of_subset_of_nonneg (subset_univ ({u, v} : Finset V))
                (f := fun u => ∑ z, |adj B u z - adj A u z|)
                (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)
              rw [sum_pair huv] at h4
              exact h4.trans hM
      rw [sum_sub_distrib] at h3
      linarith
    linarith
  · have h1 := h.fixed u i
    rw [hs.rpow_row, ← sum_adj] at h1 ⊢
    have h2 : ∑ z ∈ W i, adj B u z - ∑ z ∈ W i, adj A u z ≤ M := by
      rw [← sum_sub_distrib]
      calc _ ≤ ∑ z ∈ W i, |adj B u z - adj A u z| := sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ z, |adj B u z - adj A u z| :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
        _ ≤ M := hrow u
    linarith

end Perturb

/-! ### The rates of the rooted cycles -/

section CycleRates

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} {F : SimpleGraph V} {d : V → ℕ}

/-- The numbers of open chains with `n` links at all roots are `(1 + O(δ)) k^{n+1} / N`. -/
def ChainApprox (F : SimpleGraph V) (P : Finset (Finset V)) (k n : ℕ) (δ : ℝ) : Prop :=
  ∀ (x : V) (X : Finset V), x ∈ X → X.card ≤ 5 → ∀ u v, u ≠ x → v ≠ x →
    |chains F P n X x u v - (k : ℝ) ^ (n + 1) / Fintype.card V| ≤
      δ * ((k : ℝ) ^ (n + 1) / Fintype.card V)

lemma sum_valid (P : HostState F d) (f : V × Links V (n + 1) → ℝ)
    [DecidablePred ((cycleMoves F d n).valid P)] :
    ∑ ω with (cycleMoves F d n).valid P ω, f ω = ∑ x, ∑ c, occ F P.1 x c * f (x, c) := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun c _ => ?_
  have h : (cycleMoves F d n).valid P (x, c) ↔ Occurs F P.1 x c := Iff.rfl
  unfold occ
  by_cases h1 : Occurs F P.1 x c
  · rw [ite_eq_left (h.2 h1), ite_eq_left h1, one_mul]
  · rw [ite_eq_right fun h2 => h1 (h.1 h2), ite_eq_right h1, zero_mul]

/-- The total number of rooted cycles, (7.5). -/
lemma count_cycles {k : ℕ} {δ : ℝ} (hδ : δ ≤ 1) (hN : (0 : ℝ) < Fintype.card V)
    (P : HostState F d) (h : ChainApprox F P.1 k n δ) :
    ((cycleMoves F d n).count P : ℝ) ≤ 2 * Fintype.card V * (k : ℝ) ^ (n + 1) := by
  classical
  have hp := (mem_host.1 P.2).1
  set κ := (k : ℝ) ^ (n + 1) / Fintype.card V with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have h1 : ((cycleMoves F d n).count P : ℝ) = ∑ x, ∑ c : Links V (n + 1), occ F P.1 x c := by
    have h2 := sum_valid (n := n) P fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at h2
    rw [← h2, Moves.count]
  rw [h1]
  calc _ ≤ ∑ _x : V, ∑ _p : V, 2 * κ := by
        refine sum_le_sum fun x _ => ?_
        rw [sum_links_cons]
        refine sum_le_sum fun p _ => ?_
        calc _ = ∑ q, blk P.1 x p q * chains F P.1 n {x, p, q} x q p :=
              sum_congr rfl fun q _ => sum_occ_cons hp x p q
          _ ≤ ∑ q, blk P.1 x p q * (2 * κ) := by
              refine sum_le_sum fun q _ => ?_
              by_cases hb : ({x, p, q} : Finset V) ∈ P.1
              · obtain ⟨h3, h4, -⟩ := ne_of_card_triple (hp.1 _ hb)
                have h5 := (abs_le.1 (h x {x, p, q} (by simp) (by
                  rw [hp.1 _ hb]; norm_num) q p h4.symm h3.symm)).2
                refine mul_le_mul_of_nonneg_left ?_ (blk_nonneg _ _ _)
                have : δ * κ ≤ 1 * κ := by gcongr
                linarith
              · rw [blk_of_not hb, zero_mul, zero_mul]
          _ ≤ _ := by
              rw [← sum_mul]
              exact mul_le_of_le_one_left (by positivity) (sum_blk_le hp x p)
    _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        rw [hκ]; field_simp

/-- The roots at which a given free pair does not lie on a rooted cycle. -/
noncomputable def badRoots (F : SimpleGraph V) (P : Finset (Finset V)) (u v : V) : Finset V :=
  {u, v} ∪ (nbh (freeLeave F P) u ∪ nbh (freeLeave F P) v) ∪ (nbh F u ∪ nbh F v)

/-- The cycles through a given free pair, in one direction. -/
lemma step_sum {k : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hN : (0 : ℝ) < Fintype.card V)
    {P : Finset (Finset V)} (hp : IsPacking P) (h : ChainApprox F P k n δ) (u v : V) :
    ((Fintype.card V : ℝ) - (badRoots F P u v).card) * ((1 - δ) * ((k : ℝ) ^ (n + 1) / Fintype.card V)) ≤
      ∑ x, ∑ p, ∑ q, blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p ∧
    ∑ x, ∑ p, ∑ q, blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p ≤
      Fintype.card V * ((1 + δ) * ((k : ℝ) ^ (n + 1) / Fintype.card V)) := by
  classical
  set κ := (k : ℝ) ^ (n + 1) / Fintype.card V with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hS : ∀ x p q, ({x, u, p} : Finset V) ∈ P → ({x, v, q} : Finset V) ∈ P →
      |chains F P n {q, v, x, p, u} x q p - κ| ≤ δ * κ := by
    intro x p q h1 h2
    refine h x _ (by simp) (by simpa using card_le_five) q p ?_ ?_
    · exact (ne_of_card_triple (hp.1 _ h2)).2.1.symm
    · exact (ne_of_card_triple (hp.1 _ h1)).2.1.symm
  have hnn : ∀ x p q, 0 ≤ blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p :=
    fun x p q => mul_nonneg (mul_nonneg (blk_nonneg _ _ _) (blk_nonneg _ _ _)) (chains_nonneg _ _ _ _ _)
  constructor
  · calc _ = ∑ _x ∈ (badRoots F P u v)ᶜ, (1 - δ) * κ := by
          rw [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ _)]
      _ ≤ ∑ x ∈ (badRoots F P u v)ᶜ, ∑ p, ∑ q,
            blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p := by
          refine sum_le_sum fun x hx => ?_
          simp only [badRoots, mem_compl, mem_union, mem_insert, mem_singleton, mem_nbh, not_or] at hx
          obtain ⟨⟨⟨hxu, hxv⟩, hAu, hAv⟩, hFu, hFv⟩ := hx
          have h1 : ∃ p, ({x, u, p} : Finset V) ∈ P := by
            rcases cases_pair (F := F) hp (x := x) (u := u) hxu with h | h | h
            · exact absurd h.symm hAu
            · exact absurd h.symm hFu
            · exact h
          have h2 : ∃ q, ({x, v, q} : Finset V) ∈ P := by
            rcases cases_pair (F := F) hp (x := x) (u := v) hxv with h | h | h
            · exact absurd h.symm hAv
            · exact absurd h.symm hFv
            · exact h
          obtain ⟨p, hpb⟩ := h1
          obtain ⟨q, hqb⟩ := h2
          have h3 := (abs_le.1 (hS x p q hpb hqb)).1
          calc (1 - δ) * κ ≤ blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p := by
                rw [blk_of hpb, blk_of hqb]; linarith
            _ ≤ ∑ q, blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p :=
                single_le_sum (f := fun q =>
                  blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p)
                  (fun q _ => hnn x p q) (mem_univ q)
            _ ≤ _ := single_le_sum (f := fun p => ∑ q,
                  blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p)
                  (fun p _ => sum_nonneg fun q _ => hnn x p q) (mem_univ p)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
          sum_nonneg fun p _ => sum_nonneg fun q _ => hnn x p q
  · calc _ ≤ ∑ _x : V, (1 + δ) * κ := by
          refine sum_le_sum fun x _ => ?_
          calc _ ≤ ∑ p, ∑ q, blk P x u p * (blk P x v q * ((1 + δ) * κ)) := by
                refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
                rw [mul_assoc]
                by_cases h1 : ({x, u, p} : Finset V) ∈ P
                · by_cases h2 : ({x, v, q} : Finset V) ∈ P
                  · have h3 := (abs_le.1 (hS x p q h1 h2)).2
                    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
                      (blk_nonneg _ _ _)) (blk_nonneg _ _ _)
                    linarith
                  · rw [blk_of_not h2, zero_mul, zero_mul]
                · rw [blk_of_not h1, zero_mul, zero_mul]
            _ = (∑ p, blk P x u p) * ((∑ q, blk P x v q) * ((1 + δ) * κ)) := by
                simp only [← mul_sum, ← sum_mul]
            _ ≤ 1 * (1 * ((1 + δ) * κ)) := by
                have h1 := sum_blk_le hp x u
                have h2 := sum_blk_le hp x v
                have h3 : 0 ≤ ∑ q, blk P x v q := sum_nonneg fun q _ => blk_nonneg _ _ _
                gcongr
            _ = _ := by ring
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

lemma mem_link_unique {m : ℕ} {c : Links V m} (hc : IsInj c) {i j : Fin m} {z : V} (hi : z ∈ link c i)
    (hj : z ∈ link c j) : i = j := by
  rcases Sym2.mem_iff.1 hi with h1 | h1 <;> rcases Sym2.mem_iff.1 hj with h2 | h2
  · exact hc.fst_eq (h1.symm.trans h2)
  · exact absurd (h1.symm.trans h2) (hc.fst_ne_snd i j)
  · exact absurd (h2.symm.trans h1) (hc.fst_ne_snd j i)
  · exact hc.snd_eq (h1.symm.trans h2)

/-- The mean rate `λ`. -/
noncomputable def cycleRate (V : Type) [Fintype V] (n k : ℕ) : ℝ := (n + 2) / (Fintype.card V * k)

/-- The normalization `2 N k^j` of the proposals. -/
noncomputable def cycleNorm (V : Type) [Fintype V] (n k : ℕ) : ℝ :=
  2 * Fintype.card V * (k : ℝ) ^ (n + 1 + 1)

/-- **The rates (7.5)** of the chain of the rooted cycles with `n + 2` links. -/
theorem cycle_rates {k : ℕ} {δ c : ℝ} (hc : 1 ≤ c) (hck : c ≤ k) (hS : Setting c k F d)
    (hkN : (k : ℝ) ≤ Fintype.card V) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) {L : HostState F d → Prop}
    (h1 : ∀ P, L P → ChainApprox F P.1 k n δ) (h2 : ∀ P, L P → ChainApprox F P.1 k (n + 1) δ)
    (h3 : ∀ P, L P → ∀ ω, (cycleMoves F d (n + 1)).valid P ω →
      ChainApprox F ((cycleMoves F d (n + 1)).act P ω).1 k (n + 1) δ) :
    Rates ((cycleMoves F d (n + 1)).kernel (cycleNorm V n k)) leaveOf L k (cycleRate V n k)
      (δ + (6 + 4 * c) * k / Fintype.card V) (4 * (n + 1 + 1)) := by
  classical
  have hk : (0 : ℝ) < k := by linarith
  have hN : (0 : ℝ) < Fintype.card V := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  set q := cycleNorm V n k with hq
  have hq0 : 0 < q := by rw [hq, cycleNorm]; positivity
  set lam := cycleRate V n k with hlam
  have hlam0 : 0 < lam := by rw [hlam, cycleRate]; positivity
  set μ := cycleMoves F d (n + 1) with hμ
  have hlive : ∀ P, L P → (μ.count P : ℝ) ≤ q := fun P hP => count_cycles hδ hN P (h2 P hP)
  have hlive' : ∀ P, L P → ∀ ω, μ.valid P ω → (μ.count (μ.act P ω) : ℝ) ≤ q := fun P hP ω hω =>
    count_cycles hδ hN _ (h3 P hP ω hω)
  set ξ := (6 + 4 * c) * k / N with hξ
  have hξ0 : 0 ≤ ξ := by positivity
  -- the addition probabilities
  have hadd0 : ∀ P, L P → ∀ u v, ¬(leaveOf P).Adj u v → (∀ w, ({w, u, v} : Finset V) ∉ P.1) →
      padd (μ.kernel q) leaveOf P u v = 0 := by
    intro P hP u v huv hno
    rw [padd, ite_eq_right huv, μ.sum_kernel P (hlive P hP) (hlive' P hP)
      (fun y => adj (leaveOf y) u v) (adj_of_not huv), sum_eq_zero, zero_div]
    intro ω hω
    have hω' := (mem_filter.1 hω).2
    refine adj_of_not fun h4 => ?_
    rcases (adj_act P hω' u v).1 h4 with h5 | ⟨i, hi⟩
    · exact huv h5.1
    · have h6 : linkBlock ω.1 ω.2 i ∈ P.1 := by
        have h0 : Occurs F P.1 ω.1 ω.2 := hω'
        exact h0.2.2.1 (mem_image_of_mem _ (mem_univ i))
      rcases Sym2.eq_iff.1 (hi : s((ω.2 i).1, (ω.2 i).2) = s(u, v)) with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · exact hno ω.1 (by rw [← h7, ← h8]; exact h6)
      · exact hno ω.1 (by rw [← h7, ← h8, pair_comm]; exact h6)
  have hadd1 : ∀ P, L P → ∀ u v w, ({w, u, v} : Finset V) ∈ P.1 →
      |padd (μ.kernel q) leaveOf P u v - lam * (k / N)| ≤ lam * (k / N) * δ := by
    intro P hP u v w hw
    have hp := (mem_host.1 P.2).1
    obtain ⟨hwu, hwv, huv⟩ := ne_of_card_triple (hp.1 _ hw)
    have hna : ¬(leaveOf P).Adj u v := fun h4 => h4.1.2 _ hw ⟨by simp, by simp⟩
    have e1 : padd (μ.kernel q) leaveOf P u v = ((n + 1 : ℕ) + 1) *
        (chains F P.1 (n + 1) {w, u, v} w v u + chains F P.1 (n + 1) {w, v, u} w u v) / q := by
      rw [padd, ite_eq_right hna, μ.sum_kernel P (hlive P hP) (hlive' P hP)
        (fun y => adj (leaveOf y) u v) (adj_of_not hna)]
      congr 1
      have e2 : ∑ ω with μ.valid P ω, adj (leaveOf (μ.act P ω)) u v =
          ∑ ω with μ.valid P ω, if ∃ i, link ω.2 i = s(u, v) then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun ω hω => ?_
        have h5 := adj_act P (mem_filter.1 hω).2 u v
        by_cases h6 : ∃ i, link ω.2 i = s(u, v)
        · rw [ite_eq_left h6, adj_of (h5.2 (Or.inr h6))]
        · rw [ite_eq_right h6, adj_of_not fun h7 => (h5.1 h7).elim (fun h8 => hna h8.1) h6]
      rw [e2, sum_valid P fun ω => if ∃ i, link ω.2 i = s(u, v) then (1 : ℝ) else 0,
        count_link hp huv, sum_eq_single w]
      · rw [blk_of hw, one_mul]
      · intro x _ hx
        rw [blk_of_not, zero_mul]
        intro hb
        have h5 := hp.eq_of_mem hb hw huv (by simp) (by simp) (by simp) (by simp)
        have h6 : x ∈ ({w, u, v} : Finset V) := by rw [← h5]; simp
        obtain ⟨h7, h8, -⟩ := ne_of_card_triple (hp.1 _ hb)
        simp only [mem_insert, mem_singleton] at h6
        rcases h6 with h6 | h6 | h6
        exacts [hx h6, h7 h6, h8 h6]
      · exact fun h => absurd (mem_univ w) h
    have hc3 : ({w, u, v} : Finset V).card ≤ 5 := by rw [hp.1 _ hw]; norm_num
    have e3 := h2 P hP w {w, u, v} (by simp) hc3 v u hwv.symm hwu.symm
    have e4 := h2 P hP w {w, v, u} (by simp) (by rw [pair_comm v u]; exact hc3) u v hwu.symm hwv.symm
    rw [e1]
    set κ := (k : ℝ) ^ (n + 1 + 1) / N with hκ
    have hκ0 : 0 < κ := by positivity
    have e5 : lam * (k / N) = ((n + 1 : ℕ) + 1) * (2 * κ) / q := by
      rw [hlam, cycleRate, hq, cycleNorm, hκ]; push_cast; field_simp; ring
    rw [e5, ← sub_div, ← mul_sub, abs_div, abs_of_pos hq0, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ) + 1), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_le] at e3 e4 ⊢
    constructor <;> linarith [e3.1, e3.2, e4.1, e4.2]
  -- the deletion probabilities
  have hdel : ∀ P, L P → ∀ u v, (leaveOf P).Adj u v →
      |pdel (μ.kernel q) leaveOf P u v - lam| ≤ lam * (δ + ξ) := by
    intro P hP u v huv
    have hp := (mem_host.1 P.2).1
    have e1 : pdel (μ.kernel q) leaveOf P u v = ((n + 1 : ℕ) + 1) *
        (∑ x, ∑ p, ∑ r, blk P.1 x u p * blk P.1 x v r * chains F P.1 n {r, v, x, p, u} x r p +
          ∑ x, ∑ p, ∑ r, blk P.1 x v p * blk P.1 x u r * chains F P.1 n {r, u, x, p, v} x r p) /
          q := by
      rw [pdel, ite_eq_left huv, μ.sum_kernel P (hlive P hP) (hlive' P hP)
        (fun y => 1 - adj (leaveOf y) u v) (by rw [adj_of huv, sub_self])]
      congr 1
      have e2 : ∑ ω with μ.valid P ω, (1 - adj (leaveOf (μ.act P ω)) u v) =
          ∑ ω with μ.valid P ω, if ∃ i, link (rot ω.2) i = s(u, v) then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun ω hω => ?_
        have hω' := (mem_filter.1 hω).2
        have h5 := adj_act P hω' u v
        have h8 : ¬∃ i, link ω.2 i = s(u, v) := fun ⟨i, hi⟩ => link_not_adj P hω' hi huv
        by_cases h6 : ∃ i, link (rot ω.2) i = s(u, v)
        · rw [ite_eq_left h6, adj_of_not fun h7 => (h5.1 h7).elim (fun h9 => h9.2 h6) h8, sub_zero]
        · rw [ite_eq_right h6, adj_of (h5.2 (Or.inl ⟨huv, h6⟩)), sub_self]
      rw [e2, sum_valid P fun ω => if ∃ i, link (rot ω.2) i = s(u, v) then (1 : ℝ) else 0,
        count_step hp huv]
      congr 1
      simp only [sum_add_distrib]
    have hbad : ∀ u v, ((badRoots F P.1 u v).card : ℝ) ≤ ξ * N := by
      intro u v
      have h5 : (badRoots F P.1 u v).card ≤ 2 + (d u + d v) + (forbDeg F u + forbDeg F v) := by
        refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
          (Nat.add_le_add card_le_two ((card_union_le _ _).trans ?_))) ((card_union_le _ _).trans ?_))
        · rw [card_nbh_free P.2, card_nbh_free P.2]
        · rw [card_nbh_forb, card_nbh_forb]
      have h6 : ((badRoots F P.1 u v).card : ℝ) ≤ 2 + (d u + d v) + (forbDeg F u + forbDeg F v) := by
        exact_mod_cast h5
      have h7 := (abs_le.1 (hS.deg u)).2
      have h8 := (abs_le.1 (hS.deg v)).2
      have h9 := hS.forb u
      have h10 := hS.forb v
      have h11 : ξ * N = (6 + 4 * c) * k := by rw [hξ]; field_simp
      have h12 : c ≤ c * k := le_mul_of_one_le_right (by linarith) hk1
      rw [h11]
      linarith
    obtain ⟨a1, a2⟩ := step_sum hδ0 hN hp (h1 P hP) u v
    obtain ⟨b1, b2⟩ := step_sum hδ0 hN hp (h1 P hP) v u
    set κ := (k : ℝ) ^ (n + 1) / N with hκ
    have hκ0 : 0 < κ := by positivity
    have e5 : lam = ((n + 1 : ℕ) + 1) * (2 * (N * κ)) / q := by
      rw [hlam, cycleRate, hq, cycleNorm, hκ, pow_succ (k : ℝ) (n + 1)]; push_cast; field_simp; ring
    have low : ∀ u v, N * κ - N * κ * (δ + ξ) ≤
        (N - (badRoots F P.1 u v).card) * ((1 - δ) * κ) := by
      intro u v
      have h5 : (N - ξ * N) * ((1 - δ) * κ) ≤ (N - (badRoots F P.1 u v).card) * ((1 - δ) * κ) := by
        refine mul_le_mul_of_nonneg_right (by linarith [hbad u v]) ?_
        exact mul_nonneg (by linarith) hκ0.le
      have h6 : 0 ≤ N * κ * (ξ * δ) := by positivity
      nlinarith
    have hNκ : 0 ≤ N * κ * ξ := by positivity
    have e6 : lam * (δ + ξ) = ((n + 1 : ℕ) + 1) * (2 * (N * κ) * (δ + ξ)) / q := by
      rw [e5]; ring
    rw [e1, e6, e5, ← sub_div, ← mul_sub, abs_div, abs_of_pos hq0, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ) + 1)]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hq0.le
    have l1 := low u v
    have l2 := low v u
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨fun P u => ?_, hdel, fun P hP u v => ?_, fun P hP u => ?_, fun P hP y hy => ?_,
    fun P hP y hy u v z huv hu hv => ?_⟩
  · rw [show (nbh (leaveOf P) u).card = d u from card_nbh_free P.2 u]
    linarith [(abs_le.1 (hS.deg u)).2]
  · have hpos : 0 ≤ lam * (k / N) := by positivity
    by_cases hw : ∃ w, ({w, u, v} : Finset V) ∈ P.1
    · obtain ⟨w, hw⟩ := hw
      have h4 := (abs_le.1 (hadd1 P hP u v w hw)).2
      nlinarith
    · push Not at hw
      by_cases huv : (leaveOf P).Adj u v
      · rw [padd, ite_eq_left huv]; linarith
      · rw [hadd0 P hP u v huv hw]; linarith
  · have hp := (mem_host.1 P.2).1
    have hpos : 0 ≤ lam * (k / N) := by positivity
    set E : Finset V := {u} ∪ nbh (leaveOf P) u ∪ nbh F u with hE
    have h4 : ∀ v, |padd (μ.kernel q) leaveOf P u v - lam * (k / N)| ≤
        lam * (k / N) * δ + if v ∈ E then lam * (k / N) else 0 := by
      intro v
      by_cases hw : ∃ w, ({w, u, v} : Finset V) ∈ P.1
      · obtain ⟨w, hw⟩ := hw
        have h5 := hadd1 P hP u v w hw
        split_ifs <;> linarith
      · push Not at hw
        have h5 : padd (μ.kernel q) leaveOf P u v = 0 := by
          by_cases huv : (leaveOf P).Adj u v
          · rw [padd, ite_eq_left huv]
          · exact hadd0 P hP u v huv hw
        have h6 : v ∈ E := by
          simp only [hE, mem_union, mem_singleton, mem_nbh]
          by_cases huv : u = v
          · exact Or.inl (Or.inl huv.symm)
          rcases cases_pair (F := F) hp huv with h | h | ⟨w, hw'⟩
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
          · refine absurd ?_ (hw w)
            rw [show ({w, u, v} : Finset V) = {u, v, w} by
              ext z; simp only [mem_insert, mem_singleton]; tauto]
            exact hw'
        rw [h5, zero_sub, abs_neg, abs_of_nonneg hpos, ite_eq_left h6]
        have : 0 ≤ lam * (k / N) * δ := by positivity
        linarith
    have hEc : (E.card : ℝ) ≤ (6 + 4 * c) * k := by
      have h5 : E.card ≤ 1 + d u + forbDeg F u := by
        refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans ?_) ?_)
        · rw [card_singleton, show (nbh (leaveOf P) u).card = d u from card_nbh_free P.2 u]
        · rw [card_nbh_forb]
      have h6 : (E.card : ℝ) ≤ 1 + d u + forbDeg F u := by exact_mod_cast h5
      have h7 := (abs_le.1 (hS.deg u)).2
      have h9 := hS.forb u
      have h12 : c ≤ c * k := le_mul_of_one_le_right (by linarith) hk1
      nlinarith
    calc _ ≤ ∑ v, (lam * (k / N) * δ + if v ∈ E then lam * (k / N) else 0) :=
          sum_le_sum fun v _ => h4 v
      _ = N * (lam * (k / N) * δ) + E.card * (lam * (k / N)) := by
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, univ_inter, sum_const,
            nsmul_eq_mul]
      _ ≤ N * (lam * (k / N) * δ) + (6 + 4 * c) * k * (lam * (k / N)) := by gcongr
      _ = _ := by rw [hξ]; field_simp
  · rcases μ.of_kernel_ne_zero hy with rfl | ⟨ω, hω, rfl⟩
    · simp only [sub_self, abs_zero, sum_const_zero]
      exact Nat.cast_nonneg _
    · exact change_le P hω
  · rcases μ.of_kernel_ne_zero hy with rfl | ⟨ω, hω, rfl⟩
    · exact Or.inl hu
    · rcases (adj_act P hω u z).1 hu with h4 | ⟨i, hi⟩
      · exact Or.inl h4.1
      rcases (adj_act P hω v z).1 hv with h4 | ⟨j, hj⟩
      · exact Or.inr h4.1
      exfalso
      have h0 : Occurs F P.1 ω.1 ω.2 := hω
      have hij := mem_link_unique h0.1 (z := z) (by rw [hi]; simp) (by rw [hj]; simp)
      rw [hij, hj] at hi
      exact huv (Sym2.congr_left.1 hi).symm

end CycleRates

end StsV4.Host

namespace StsV4.Host
open Finset StsV4.Local StsV4.Local.Prescription

/-! ### Lemma 7.3 -/

section Smooth

/-- A symmetric chain that reaches `E` from almost every state of `E'`: then `E'` is not much larger
than `E`. -/
lemma card_le_of_iter {Ω : Type} [Fintype Ω] {K : Ω → Ω → ℝ} (hK : Stoch K)
    (hc : ∀ y, ∑ x, K x y = 1) (E E' : Ω → Prop) [DecidablePred E] [DecidablePred E'] (n : ℕ) {ν : ℝ}
    (h : ∀ x, E' x → iter K (fun x => ¬E x) n x ≤ ν) :
    ((univ.filter E').card : ℝ) - (univ.filter E).card ≤ ν * (univ.filter E').card := by
  have h1 : ∑ x, iter K E n x = (univ.filter E).card := by
    rw [sum_iter hK hc, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [iter]
    by_cases hx : E x <;> simp [hx]
  have h2 : ∑ x ∈ univ.filter E', (1 - ν) ≤ ∑ x, iter K E n x := by
    refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun x _ _ => iter_nonneg hK E n x)
    have h3 := iter_compl hK E n x
    have h4 := h x (mem_filter.1 hx).2
    linarith
  rw [h1, sum_const, nsmul_eq_mul] at h2
  linarith

/-- **The chain of the rooted alternating cycles smooths the free leave.** Here `n + 2` is the number
of links of the cycles. From every packing that passes the tests with the multiplier `a'` the chain
reaches, after `s = O(N k)` steps, a packing that passes the tests with the multiplier `a`, outside a
negligible probability. -/
theorem cycle_smoothing {a a' c : ℝ} (ha : 0 < a) (ha' : 0 < a') (hc : 1 ≤ c) (R Q : ℕ) {n : ℕ}
    (hn : minLinks R ≤ n) : ∃ T : ℝ, 1 ≤ T ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {t : ℝ}
      {F : SimpleGraph V} {d : V → ℕ}, Scale R t k (Fintype.card V) → T ≤ t → Setting c k F d →
      0 < cycleNorm V n k ∧ ∃ s : ℕ, ∀ P : HostState F d, Tests k a' (nbh F) (leaveOf P) →
        iter ((cycleMoves F d (n + 1)).kernel (cycleNorm V n k))
          (fun P => ¬Tests k a (nbh F) (leaveOf P)) s P ≤ ((Fintype.card V : ℝ) ^ Q)⁻¹ := by
  set a₀ := a' + a with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  obtain ⟨T₁, hT₁, h1⟩ := chain_count_scale (R := R) (B := 5) hc (by linarith : 0 < 2 * a₀) hn
  obtain ⟨T₂, hT₂, h2⟩ := chain_count_scale (R := R) (B := 5) hc (by linarith : 0 < 2 * a₀)
    (Nat.le_succ_of_le hn)
  set E := chainErr (2 * a₀) c 5 n + chainErr (2 * a₀) c 5 (n + 1) with hE
  have hE1 := chainErr_nonneg hc (by linarith : 0 < 2 * a₀) 5 n
  have hE2 := chainErr_nonneg hc (by linarith : 0 < 2 * a₀) 5 (n + 1)
  have hE0 : 0 ≤ E := by rw [hE]; linarith
  obtain ⟨T₃, hT₃, h3⟩ := smoothing_engine (w := c) ha (by linarith : 0 ≤ E + (6 + 4 * c))
    (M₀ := 4 * (n + 1 + 1)) (by omega) R Q 3
  refine ⟨max T₁ (max T₂ (max T₃ (max c (max E (max ((4 * (n + 1 + 1) : ℕ) / a₀)
    (max (n + 2) (8 * a' / a + 2))))))), hT₁.trans (le_max_left _ _), ?_⟩
  intro V _ _ k t F d hs hTt hS
  simp only [max_le_iff] at hTt
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hTt
  have ht := hs.pos
  have h1t := hs.one_le
  have hN := hs.N_pos
  have hk := hs.k_pos
  have htk : t ≤ k := by
    rw [← hs.pow]
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 20 := pow_le_pow_right₀ h1t (by norm_num)
  have hkN := hs.k_le_N
  have ht6 : t ≤ t ^ 6 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 6 := pow_le_pow_right₀ h1t (by norm_num)
  have hq0 : 0 < cycleNorm V n k := by unfold cycleNorm; positivity
  refine ⟨hq0, ?_⟩
  set L : HostState F d → Prop := fun P => Tests k a₀ (nbh F) (leaveOf P) with hL
  set δ := E / t ^ 6 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have hap1 : ∀ P : HostState F d, Tests k (2 * a₀) (nbh F) (leaveOf P) →
      ChainApprox F P.1 k n δ := by
    intro P hP x X hx hX u v hu hv
    refine (h1 hs g1 hS P.2 hP hx hX u v hu hv).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hδ]; gcongr; rw [hE]; linarith
  have hap2 : ∀ P : HostState F d, Tests k (2 * a₀) (nbh F) (leaveOf P) →
      ChainApprox F P.1 k (n + 1) δ := by
    intro P hP x X hx hX u v hu hv
    refine (h2 hs g2 hS P.2 hP hx hX u v hu hv).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hδ]; gcongr; rw [hE]; linarith
  have hrates := cycle_rates (n := n) hc (g4.trans htk) hS hkN hδ0 hδ1 (L := L)
    (fun P hP => hap1 P (hP.mono (by linarith))) (fun P hP => hap2 P (hP.mono (by linarith)))
    (fun P hP ω hω => hap2 _ (by
      have h4 := Tests.perturb hs hP (change_le P hω) (δ := a₀) (by
        rw [div_le_iff₀ ha₀0] at g6
        calc ((4 * (n + 1 + 1) : ℕ) : ℝ) ≤ a₀ * t := by linarith
          _ = a₀ * t ^ 1 := by rw [pow_one]
          _ ≤ a₀ * t ^ 14 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t (by norm_num)) ha₀0.le)
      rwa [← two_mul] at h4))
  have hK := (cycleMoves F d (n + 1)).stoch hq0
  have hl0 : 0 < cycleRate V n k := by unfold cycleRate; positivity
  have hNk : (n : ℝ) + 2 ≤ Fintype.card V * k := by
    have h5 : (1 : ℝ) ≤ Fintype.card V := hs.one_le_k.trans hkN
    nlinarith
  have hl1 : cycleRate V n k ≤ 1 := by
    unfold cycleRate; rw [div_le_one (by positivity)]; exact hNk
  have hrates' : Rates ((cycleMoves F d (n + 1)).kernel (cycleNorm V n k)) leaveOf L k
      (cycleRate V n k) ((E + (6 + 4 * c)) / t ^ 6) (4 * (n + 1 + 1)) := by
    have hle : δ + (6 + 4 * c) * k / Fintype.card V ≤ (E + (6 + 4 * c)) / t ^ 6 := by
      have h5 : (k : ℝ) / Fintype.card V ≤ 1 / t ^ 6 := by
        rw [div_le_div_iff₀ hN (by positivity), one_mul]
        refine le_trans ?_ hs.k_mul_le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t (by norm_num)) hk.le
      have e1 : δ + (6 + 4 * c) * k / Fintype.card V =
          E / t ^ 6 + (6 + 4 * c) * (k / Fintype.card V) := by rw [hδ]; ring
      have e2 : (E + (6 + 4 * c)) / t ^ 6 = E / t ^ 6 + (6 + 4 * c) * (1 / t ^ 6) := by ring
      rw [e1, e2]
      gcongr
    exact ⟨hrates.deg, fun P hP u v huv => (hrates.del P hP u v huv).trans (by gcongr), hrates.add_pt,
      fun P hP u => (hrates.add_row P hP u).trans (by gcongr), hrates.jump, hrates.matching⟩
  obtain ⟨s, hs1, hs2⟩ := exists_steps hl0 hl1 ha ha'
  refine ⟨s, fun P hP => ?_⟩
  refine h3 (gr := leaveOf) (L := L) (W := nbh F) hs g3 hK hrates' hl0 hl1 ?_ ?_ s ha'.le le_rfl
    (fun P hP => hP) hs1 ?_ P hP
  · have h5 : (1 : ℝ) ≤ Fintype.card V := hs.one_le_k.trans hkN
    exact le_self_pow₀ h5 (by norm_num)
  · intro v; rw [card_nbh_forb]; exact hS.forb v
  · have h5 : (1 : ℝ) ≤ Fintype.card V := hs.one_le_k.trans hkN
    have h6 : 8 * a' / (a * cycleRate V n k) ≤ 8 * a' / a * (Fintype.card V * k) := by
      unfold cycleRate
      have h7 : 8 * a' / (a * (((n : ℝ) + 2) / (Fintype.card V * k))) =
          8 * a' / a * (Fintype.card V * k) / (n + 2) := by field_simp
      rw [h7]
      refine div_le_self (by positivity) ?_
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have h7 : 8 * a' / a * (Fintype.card V * k) ≤ (Fintype.card V - 2) * (Fintype.card V) ^ 2 := by
      have h8 : 8 * a' / a ≤ Fintype.card V - 2 := by linarith
      have h9 : (Fintype.card V : ℝ) * k ≤ (Fintype.card V : ℝ) ^ 2 := by rw [sq]; gcongr
      have h10 : 0 ≤ 8 * a' / a := by positivity
      exact mul_le_mul h8 h9 (by positivity) (h10.trans h8)
    have h8 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := one_le_pow₀ h5
    calc (s : ℝ) + 1 ≤ (Fintype.card V - 2) * (Fintype.card V : ℝ) ^ 2 + 2 := by linarith
      _ ≤ _ := by rw [pow_succ (Fintype.card V : ℝ) 2]; linarith

lemma card_state (F : SimpleGraph V) [Fintype V] [DecidableEq V] {d : V → ℕ} (k : ℕ) (a : ℝ)
    [DecidablePred fun P : HostState F d => Tests k a (nbh F) (leaveOf P)] :
    (univ.filter fun P : HostState F d => Tests k a (nbh F) (leaveOf P)).card = Z k a F d := by
  refine card_bij (fun P _ => P.1) (fun P hP => ?_) (fun P _ P' _ h => Subtype.ext h) fun P hP => ?_
  · exact mem_goodHost.2 ⟨P.2, (mem_filter.1 hP).2⟩
  · obtain ⟨h1, h2⟩ := mem_goodHost.1 hP
    exact ⟨⟨P, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩, rfl⟩

/-- **Lemma 7.3** in terms of `t = k^{1/20}`: `Z_{a'}(F, d) - Z_a(F, d) ≤ N^{-Q} Z_{a'}(F, d)`. -/
theorem smoothing_scale {a a' c : ℝ} (ha : 0 < a) (ha' : 0 < a') (hc : 1 ≤ c) (R Q : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {t : ℝ} {F : SimpleGraph V}
      {d : V → ℕ}, Scale R t k (Fintype.card V) → T ≤ t → Setting c k F d →
      (Z k a' F d : ℝ) - Z k a F d ≤ ((Fintype.card V : ℝ) ^ Q)⁻¹ * Z k a' F d := by
  classical
  obtain ⟨T, hT, h⟩ := cycle_smoothing ha ha' hc R Q (n := minLinks R) le_rfl
  refine ⟨T, hT, ?_⟩
  intro V _ _ k t F d hs hTt hS
  obtain ⟨hq, s, h1⟩ := h hs hTt hS
  have h2 := card_le_of_iter ((cycleMoves F d (minLinks R + 1)).stoch hq)
    ((cycleMoves F d (minLinks R + 1)).column hq) (fun P => Tests k a (nbh F) (leaveOf P))
    (fun P => Tests k a' (nbh F) (leaveOf P)) s h1
  rwa [card_state, card_state] at h2

end Smooth

end StsV4.Host

namespace StsV4.Host

open Finset StsV4.Local StsV4.Local.Prescription

/-! ### The results in the range `k ≍ N^κ` -/

/-- **Lemma 7.3.** Let `0 < κ ≤ 1/200` and `k ≍ N^κ`, and assume (7.1). For all fixed `a, a' > 0` and
every `K`, for `N ≥ N₀`, `Z_{a'}(F, d) - Z_a(F, d) ≤ N^{-K} Z_{a'}(F, d)`. The bound `N₀` does not
depend on `F` and `d`. -/
theorem lemma_7_3 {κ c a a' : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (ha : 0 < a)
    (ha' : 0 < a') (K : ℕ) : ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ),
      Range κ c k (Fintype.card V) → Setting c k F d →
      (Z k a' F d : ℝ) - Z k a F d ≤ ((Fintype.card V : ℝ) ^ K)⁻¹ * Z k a' F d := by
  obtain ⟨T, hT, h⟩ := smoothing_scale ha ha' hc (expo κ) K
  obtain ⟨N₀, hN₀⟩ := Range.scale hκ hκ1 hc T
  refine ⟨N₀, fun {V} _ _ hN k F d hR hS => ?_⟩
  obtain ⟨hs, hTt⟩ := hN₀ k _ hN hR
  exact h hs hTt hS

/-- **Lemma 7.3 for the uniform law:** among the packings with free leave in `𝒢_{a'}(F)`, those whose
free leave is not in `𝒢_a(F)` have a negligible proportion. The case `a' = 1`, `a = 1/2` is used in
Proposition 7.4. -/
theorem lemma_7_3_uniform {κ c a a' : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (ha : 0 < a)
    (haa : a ≤ a') (K : ℕ) : ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ),
      Range κ c k (Fintype.card V) → Setting c k F d →
      ((goodHost k a' F d \ goodHost k a F d).card : ℝ) ≤
        ((Fintype.card V : ℝ) ^ K)⁻¹ * (goodHost k a' F d).card := by
  obtain ⟨N₀, h⟩ := lemma_7_3 hκ hκ1 hc ha (ha.trans_le haa) K
  refine ⟨N₀, fun {V} _ _ hN k F d hR hS => ?_⟩
  have h1 := h hN k F d hR hS
  have h2 := card_sdiff_add_card_eq_card (goodHost_mono (k := k) haa F d)
  have h3 : ((goodHost k a' F d \ goodHost k a F d).card : ℝ) + (goodHost k a F d).card =
      (goodHost k a' F d).card := by exact_mod_cast h2
  unfold Z at h1
  linarith

end StsV4.Host

end
