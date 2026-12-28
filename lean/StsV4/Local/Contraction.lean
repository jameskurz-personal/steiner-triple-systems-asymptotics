module

public import StsV4.Local.Toggles
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Contraction along chains

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proposition 4.7 and equation (7.10) of *The Asymptotic Number of Steiner Triple Systems* (v5.0,
Concept DOI 10.5281/zenodo.25651760) as one theorem about approximate laws. Section 4 is the case `F = ⊥`
with the main term `M̂`; Section 7 has a general forbidden graph `F` and the main term `M`.

* `ContractionHyp`: the hypotheses that both sections verify.
* `sum_free_fresh`, `sum_block_fresh`, `sum_link_fresh`: summation over one fresh point.
* `dummy_words`: words with at least one dummy step contribute `𝔡(𝒮) + O(w (η δ + ε))`.
* `word_weight_le`, `Dominated.sumRep_le`: sequences with repeated points contribute `O(w δ / h)`.
* `abs_choiceSum_le`: the gain `θ^{|E| - k}` at clean steps, for polynomials of degree `k`.
* `CleanFactor`, `centred_main_bound`: the unrestricted centred sum of the main term. Clean steps on
  pairs of `F` are counted in `sum_forbSeqs_le`.
* `cleanFactor_mainTerm`: `M` satisfies `CleanFactor`. For `M̂` see `Pinning/Marginals`.
* `centred_prob_bound`: the unrestricted centred sum of the probabilities, by the operator norm.
* `contraction`: **the contraction theorem**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Local

open Finset Prescription

/-! ### Polynomials in indicators and the gain at clean steps -/

section Poly

variable {ι : Type*} [DecidableEq ι]

/-- The monomial `∏_{e ∈ Q} ε_e` in the indicators `ε_e = 1[e ∈ R]`. -/
def mono (Q : Finset ι) : Finset ι → ℝ := fun R => if Q ⊆ R then 1 else 0

/-- Polynomials of degree at most `k` in the indicators. -/
def Poly (ι : Type*) [DecidableEq ι] (k : ℕ) : Submodule ℝ (Finset ι → ℝ) :=
  Submodule.span ℝ (mono '' {Q | Q.card ≤ k})

lemma mono_mem {Q : Finset ι} {k : ℕ} (h : Q.card ≤ k) : mono Q ∈ Poly ι k :=
  Submodule.subset_span ⟨Q, h, rfl⟩

lemma Poly.mono {k l : ℕ} (h : k ≤ l) : Poly ι k ≤ Poly ι l :=
  Submodule.span_mono (Set.image_mono fun _ hQ => le_trans hQ h)

lemma const_mem (r : ℝ) (k : ℕ) : (fun _ => r) ∈ Poly ι k := by
  have h : (fun _ => r) = r • StsV4.Local.mono (∅ : Finset ι) := by
    funext R; simp [StsV4.Local.mono]
  rw [h]
  exact Submodule.smul_mem _ _ (mono_mem (by simp))

lemma mul_mem {p q : Finset ι → ℝ} {k l : ℕ} (hp : p ∈ Poly ι k) (hq : q ∈ Poly ι l) :
    p * q ∈ Poly ι (k + l) := by
  have h := Submodule.mul_mem_mul hp hq
  rw [Poly, Poly, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨Q, hQ, rfl⟩, _, ⟨Q', hQ', rfl⟩, rfl⟩
  refine ⟨Q ∪ Q', (card_union_le _ _).trans (Nat.add_le_add hQ hQ'), ?_⟩
  funext R
  simp only [StsV4.Local.mono, Pi.mul_apply, union_subset_iff]
  by_cases h1 : Q ⊆ R <;> by_cases h2 : Q' ⊆ R <;> simp [h1, h2]

/-- The difference with respect to one indicator. -/
def delta (e : ι) (q : Finset ι → ℝ) : Finset ι → ℝ := fun R => q (insert e R) - q (R.erase e)

lemma delta_mono (e : ι) (Q : Finset ι) :
    delta e (mono Q) = if e ∈ Q then mono (Q.erase e) else 0 := by
  funext R
  have h1 : Q ⊆ insert e R ↔ Q.erase e ⊆ R := by
    rw [← subset_insert_iff]
  have h2 : Q ⊆ R.erase e ↔ Q ⊆ R ∧ e ∉ Q := subset_erase
  by_cases he : e ∈ Q
  · simp [delta, mono, h1, h2, he]
  · simp [delta, mono, h1, h2, he]

/-- Differences lower the degree. -/
lemma delta_mem {q : Finset ι → ℝ} {k : ℕ} (hq : q ∈ Poly ι (k + 1)) (e : ι) :
    delta e q ∈ Poly ι k := by
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Q, hQ, rfl⟩ := hx
    rw [delta_mono]
    split_ifs with he
    · refine mono_mem ?_
      have h1 := card_erase_add_one he
      have h2 : Q.card ≤ k + 1 := hQ
      omega
    · exact Submodule.zero_mem _
  | zero =>
    have h : delta e (0 : Finset ι → ℝ) = 0 := by funext R; simp [delta]
    rw [h]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h : delta e (x + y) = delta e x + delta e y := by
      funext R; simp only [delta, Pi.add_apply]; ring
    rw [h]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have h : delta e (r • x) = r • delta e x := by
      funext R; simp only [delta, Pi.smul_apply, smul_eq_mul]; ring
    rw [h]; exact Submodule.smul_mem _ _ hx

lemma delta_eq_zero {q : Finset ι → ℝ} (hq : q ∈ Poly ι 0) (e : ι) : delta e q = 0 := by
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Q, hQ, rfl⟩ := hx
    rw [delta_mono, card_eq_zero.1 (Nat.le_zero.1 hQ)]
    simp
  | zero => funext R; simp [delta]
  | add x y _ _ hx hy =>
    have h : delta e (x + y) = delta e x + delta e y := by
      funext R; simp only [delta, Pi.add_apply]; ring
    rw [h, hx, hy, add_zero]
  | smul r x _ hx =>
    have h : delta e (r • x) = r • delta e x := by
      funext R; simp only [delta, Pi.smul_apply, smul_eq_mul]; ring
    rw [h, hx, smul_zero]

/-- The sum over the choices between real and dummy at the steps in `E`: a real step has the factor
`u e`, a dummy step the factor `-y`. -/
noncomputable def choiceSum (u : ι → ℝ) (y : ℝ) (E : Finset ι) (q : Finset ι → ℝ) : ℝ :=
  ∑ R ∈ E.powerset, (∏ e ∈ R, u e) * (-y) ^ (E \ R).card * q R

lemma choiceSum_insert (u : ι → ℝ) (y : ℝ) {E : Finset ι} {e : ι} (he : e ∉ E)
    (q : Finset ι → ℝ) : choiceSum u y (insert e E) q =
      (u e - y) * choiceSum u y E q + u e * choiceSum u y E (delta e q) := by
  rw [choiceSum, sum_powerset_insert he, choiceSum, choiceSum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun R hR => ?_
  have hRE := mem_powerset.1 hR
  have heR : e ∉ R := fun h => he (hRE h)
  have h1 : (insert e E \ R).card = (E \ R).card + 1 := by
    rw [insert_sdiff_of_notMem _ heR, card_insert_of_notMem fun h => he (mem_sdiff.1 h).1]
  have h2 : insert e E \ insert e R = E \ R := by
    ext z
    simp only [mem_sdiff, mem_insert, not_or]
    constructor
    · rintro ⟨h | h, h3, h4⟩
      · exact absurd h h3
      · exact ⟨h, h4⟩
    · rintro ⟨h, h4⟩
      exact ⟨Or.inr h, fun h3 => he (h3 ▸ h), h4⟩
  rw [h1, h2, prod_insert heR, delta, erase_eq_of_notMem heR]
  ring

/-- **The gain at clean steps.** If the two choices at every step in `E` cancel up to the factor `θ`,
and the remaining factor is a bounded polynomial of degree at most `k` in the choices, then the sum
over all choices gains `θ^{|E| - k}`. -/
theorem abs_choiceSum_le {u : ι → ℝ} {y θ c : ℝ} (hy : 0 ≤ y) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hc : 0 ≤ c)
    (E : Finset ι) : ∀ (k : ℕ) (q : Finset ι → ℝ) (Q : ℝ), q ∈ Poly ι k → (∀ R ⊆ E, |q R| ≤ Q) →
      (∀ e ∈ E, |u e| ≤ c * y) → (∀ e ∈ E, |u e - y| ≤ c * θ * y) →
      |choiceSum u y E q| ≤ Q * (3 * c * y) ^ E.card * θ ^ (E.card - k) := by
  induction E using Finset.induction_on with
  | empty =>
    intro k q Q _ hQ _ _
    simpa [choiceSum] using hQ ∅ (by simp)
  | insert e E he ih =>
    intro k q Q hq hQ hu hu'
    have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ ∅ (by simp))
    have h1 := ih k q Q hq (fun R hR => hQ R (hR.trans (subset_insert _ _)))
      (fun z hz => hu z (mem_insert_of_mem hz)) fun z hz => hu' z (mem_insert_of_mem hz)
    have hue := hu e (mem_insert_self _ _)
    have hue' := hu' e (mem_insert_self _ _)
    set n := E.card
    have hb : 0 ≤ (3 * c * y) ^ n := by positivity
    have h2 : |choiceSum u y E (delta e q)| ≤ 2 * Q * (3 * c * y) ^ n * θ ^ (n + 1 - k) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [delta_eq_zero hq]
        simp only [choiceSum, Pi.zero_apply, mul_zero, sum_const_zero, abs_zero]
        positivity
      · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        have h3 := ih l (delta e q) (2 * Q) (delta_mem hq e) (fun R hR => ?_)
          (fun z hz => hu z (mem_insert_of_mem hz)) fun z hz => hu' z (mem_insert_of_mem hz)
        · rwa [Nat.add_sub_add_right]
        · have h4 := hQ (insert e R) (insert_subset_insert _ hR)
          have h5 := hQ (R.erase e) ((erase_subset _ _).trans (hR.trans (subset_insert _ _)))
          rw [delta]
          exact (abs_sub _ _).trans (by linarith)
    have h3 : θ * θ ^ (n - k) ≤ θ ^ (n + 1 - k) := by
      rcases le_or_gt k n with h | h
      · rw [Nat.succ_sub h, pow_succ']
      · rw [Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
        exact hθ1
    rw [choiceSum_insert u y he, card_insert_of_notMem he]
    calc |(u e - y) * choiceSum u y E q + u e * choiceSum u y E (delta e q)|
        ≤ |u e - y| * |choiceSum u y E q| + |u e| * |choiceSum u y E (delta e q)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (c * θ * y) * (Q * (3 * c * y) ^ n * θ ^ (n - k)) +
          (c * y) * (2 * Q * (3 * c * y) ^ n * θ ^ (n + 1 - k)) := by gcongr
      _ = c * y * Q * (3 * c * y) ^ n * (θ * θ ^ (n - k)) +
          (c * y) * (2 * Q * (3 * c * y) ^ n * θ ^ (n + 1 - k)) := by ring
      _ ≤ c * y * Q * (3 * c * y) ^ n * θ ^ (n + 1 - k) +
          (c * y) * (2 * Q * (3 * c * y) ^ n * θ ^ (n + 1 - k)) := by gcongr
      _ = Q * (3 * c * y) ^ (n + 1) * θ ^ (n + 1 - k) := by ring

end Poly

variable {V : Type*} [DecidableEq V]

/-! ### Peeling off the first link -/

section Peel

variable {m : ℕ}

/-- The dummy steps after the first one. -/
def tailSet (K : Finset (Fin (m + 2))) : Finset (Fin (m + 1)) := univ.filter fun i => i.succ ∈ K

lemma mem_tailSet {K : Finset (Fin (m + 2))} {i : Fin (m + 1)} : i ∈ tailSet K ↔ i.succ ∈ K := by
  simp [tailSet]

lemma card_tailSet (K : Finset (Fin (m + 2))) :
    K.card = (if 0 ∈ K then 1 else 0) + (tailSet K).card := by
  have h : ∀ L : Finset (Fin (m + 2)), L.card = ∑ i, if i ∈ L then 1 else 0 := fun L => by simp
  rw [h K, Fin.sum_univ_succ, tailSet, card_filter]

/-- The prescription of the first step: nothing for a dummy step, a free pair for a real step. -/
def firstStep (a p : V) (K : Finset (Fin (m + 2))) : Prescription V :=
  if 0 ∈ K then ∅ else pair s(a, p)

/-- A chain is its first step, its first link and the remaining chain. -/
lemma chain_cons (x a b p q : V) (c : Links V m) (K : Finset (Fin (m + 2))) :
    chain x a b (Fin.cons (p, q) c : Links V (m + 1)) K =
      firstStep a p K ∪ block {x, p, q} ∪ chain x q b c (tailSet K) := by
  have h0 : linkBlock x (Fin.cons (p, q) c : Links V (m + 1)) 0 = {x, p, q} := rfl
  have h1 : ∀ i : Fin m, linkBlock x (Fin.cons (p, q) c : Links V (m + 1)) i.succ = linkBlock x c i :=
    fun i => rfl
  have h2 : step a b (Fin.cons (p, q) c : Links V (m + 1)) 0 = s(a, p) := by
    rw [step, stepL_zero, stepR_cons_zero]
  have h3 : ∀ i : Fin (m + 1), step a b (Fin.cons (p, q) c : Links V (m + 1)) i.succ = step q b c i :=
    fun i => by rw [step, stepL_cons_succ, stepR_cons_succ]; rfl
  have hb : (firstStep a p K).blocks = ∅ := by unfold firstStep; split_ifs <;> rfl
  ext z
  · simp only [chain, blocks_union, hb, empty_union, blocks_block, mem_union, mem_singleton, mem_image,
      mem_univ, true_and, Fin.exists_fin_succ, h0, h1, eq_comm (a := z)]
  · simp only [chain, free_union, free_block, union_empty, mem_union, mem_image, mem_compl,
      Fin.exists_fin_succ, h2, h3, mem_tailSet]
    refine or_congr ?_ Iff.rfl
    unfold firstStep
    by_cases h : 0 ∈ K <;> simp [h, eq_comm]

/-- Reversal is an involution. -/
lemma revLinks_revLinks (c : Links V m) : revLinks (revLinks c) = c := by
  funext i; simp [revLinks]

lemma fresh_revLinks {X : Finset V} {c : Links V m} (h : Fresh X c) : Fresh X (revLinks c) :=
  fun i => ⟨(h i.rev).2, (h i.rev).1⟩

lemma isInj_revLinks {c : Links V m} (h : IsInj c) : IsInj (revLinks c) := by
  have h1 : point (revLinks c) = point c ∘ fun p => (p.1.rev, !p.2) := by
    funext ⟨i, s⟩
    cases s <;> simp [point, revLinks]
  rw [IsInj, h1]
  refine h.comp fun p q hpq => ?_
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  simp only [Prod.mk.injEq, Fin.rev_inj, Bool.not_inj_iff] at hpq
  exact Prod.ext hpq.1 hpq.2

lemma isInj_cons {p q : V} {c : Links V m} : IsInj (Fin.cons (p, q) c : Links V (m + 1)) ↔
    p ≠ q ∧ (∀ i, (c i).1 ≠ p ∧ (c i).2 ≠ p ∧ (c i).1 ≠ q ∧ (c i).2 ≠ q) ∧ IsInj c := by
  have key : ∀ i s, point (Fin.cons (p, q) c : Links V (m + 1)) (Fin.succ i, s) = point c (i, s) :=
    fun i s => rfl
  have k0 : point (Fin.cons (p, q) c : Links V (m + 1)) (0, false) = p := rfl
  have k1 : point (Fin.cons (p, q) c : Links V (m + 1)) (0, true) = q := rfl
  constructor
  · intro h
    refine ⟨fun e => ?_, fun i => ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩, fun u v e => ?_⟩
    · simpa using h (k0.trans (e.trans k1.symm))
    · simpa using h ((key i false).trans (e.trans k0.symm))
    · simpa using h ((key i true).trans (e.trans k0.symm))
    · simpa using h ((key i false).trans (e.trans k1.symm))
    · simpa using h ((key i true).trans (e.trans k1.symm))
    · have h1 := h ((key u.1 u.2).trans (e.trans (key v.1 v.2).symm))
      simp only [Prod.mk.injEq, Fin.succ_inj] at h1
      exact Prod.ext h1.1 h1.2
  · rintro ⟨h1, h2, h3⟩ ⟨i, s⟩ ⟨j, t⟩ e
    revert e
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · cases s <;> cases t <;> intro e
      · rfl
      · exact absurd e h1
      · exact absurd e.symm h1
      · rfl
    · intro e
      exfalso
      rw [key] at e
      cases s <;> cases t
      · exact (h2 j).1 e.symm
      · exact (h2 j).2.1 e.symm
      · exact (h2 j).2.2.1 e.symm
      · exact (h2 j).2.2.2 e.symm
    · intro e
      exfalso
      rw [key] at e
      cases s <;> cases t
      · exact (h2 i).1 e
      · exact (h2 i).2.2.1 e
      · exact (h2 i).2.1 e
      · exact (h2 i).2.2.2 e
    · intro e
      rw [key, key] at e
      have := h3 e
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]

variable [Fintype V]

/-- Sums over injective chains are invariant under reversal. -/
lemma sumInj_rev (X : Finset V) (f : Links V m → ℝ) :
    sumInj X (fun c => f (revLinks c)) = sumInj X f := by
  classical
  refine sum_nbij' revLinks revLinks ?_ ?_ (fun c _ => revLinks_revLinks c)
    (fun c _ => revLinks_revLinks c) fun _ _ => rfl <;>
  · intro c hc
    have h := (mem_filter.1 hc).2
    exact mem_filter.2 ⟨mem_univ _, fresh_revLinks h.1, isInj_revLinks h.2⟩

/-- An injective sum is a sum over the first link and over the remaining chain. -/
lemma sumInj_cons (X : Finset V) (f : Links V (m + 1) → ℝ) :
    sumInj X f = ∑ p ∈ Xᶜ, ∑ q ∈ (insert p X)ᶜ,
      sumInj (insert q (insert p X)) fun c => f (Fin.cons (p, q) c) := by
  classical
  have h1 : ∀ p q (c : Links V m), (Fresh X (Fin.cons (p, q) c : Links V (m + 1)) ∧
      IsInj (Fin.cons (p, q) c : Links V (m + 1))) ↔ p ∈ Xᶜ ∧ q ∈ (insert p X)ᶜ ∧
        (Fresh (insert q (insert p X)) c ∧ IsInj c) := by
    intro p q c
    rw [isInj_cons]
    simp only [Fresh, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, mem_compl, mem_insert, not_or]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5, h6⟩
      exact ⟨h1, ⟨h4.symm, h2⟩, fun i => ⟨⟨(h5 i).2.2.1, (h5 i).1, (h3 i).1⟩,
        (h5 i).2.2.2, (h5 i).2.1, (h3 i).2⟩, h6⟩
    · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
      exact ⟨⟨⟨h1, h3⟩, fun i => ⟨(h4 i).1.2.2, (h4 i).2.2.2⟩⟩, Ne.symm h2,
        fun i => ⟨(h4 i).1.2.1, (h4 i).2.2.1, (h4 i).1.1, (h4 i).2.1⟩, h5⟩
  rw [sumInj, sum_filter, ← (Fin.consEquiv fun _ : Fin (m + 1) => V × V).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [← sum_filter_add_sum_filter_not univ (fun p => p ∈ Xᶜ)]
  have hz : ∀ p ∈ univ.filter (fun p => p ∉ Xᶜ), (∑ q, ∑ c : Links V m,
      if Fresh X (Fin.cons (p, q) c : Links V (m + 1)) ∧
        IsInj (Fin.cons (p, q) c : Links V (m + 1)) then f (Fin.cons (p, q) c) else 0) = 0 := by
    intro p hp
    refine sum_eq_zero fun q _ => sum_eq_zero fun c _ => ?_
    exact ite_eq_right fun h => (mem_filter.1 hp).2 ((h1 p q c).1 h).1
  refine (congrArg₂ (· + ·) rfl (sum_eq_zero hz)).trans ?_
  rw [add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter_add_sum_filter_not univ (fun q => q ∈ (insert p X)ᶜ)]
  have hz : ∀ q ∈ univ.filter (fun q => q ∉ (insert p X)ᶜ), (∑ c : Links V m,
      if Fresh X (Fin.cons (p, q) c : Links V (m + 1)) ∧
        IsInj (Fin.cons (p, q) c : Links V (m + 1)) then f (Fin.cons (p, q) c) else 0) = 0 := by
    intro q hq
    refine sum_eq_zero fun c _ => ?_
    exact ite_eq_right fun h => (mem_filter.1 hq).2 ((h1 p q c).1 h).2.1
  refine (congrArg₂ (· + ·) rfl (sum_eq_zero hz)).trans ?_
  rw [add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun q hq => ?_
  rw [sumInj, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  have h2 := h1 p q c
  simp only [hp, hq, true_and] at h2
  exact if_congr h2 rfl rfl

/-- A word is the factor of its first step times the word of the remaining chain. -/
lemma word_cons (h : ℝ) (f : Prescription V → ℝ) (S : Prescription V) (x a b p q : V)
    (c : Links V m) (K : Finset (Fin (m + 2))) :
    word h f S x a b (Fin.cons (p, q) c : Links V (m + 1)) K =
      (if 0 ∈ K then (Fintype.card V : ℝ)⁻¹ else h⁻¹) *
        word h f (S ∪ firstStep a p K ∪ block {x, p, q}) x q b c (tailSet K) := by
  have h1 := card_tailSet K
  have h2 : (tailSet K).card ≤ m + 1 := by simpa using card_le_univ (tailSet K)
  rw [word, word, chain_cons, ← union_assoc', ← union_assoc']
  by_cases h0 : 0 ∈ K
  · simp only [h0, ite_true] at h1 ⊢
    rw [h1, show m + 1 + 1 - (1 + (tailSet K).card) = m + 1 - (tailSet K).card by omega, pow_add]
    ring
  · simp only [h0, ite_false, zero_add] at h1 ⊢
    rw [h1, show m + 1 + 1 - (tailSet K).card = (m + 1 - (tailSet K).card) + 1 by omega, pow_succ]
    ring

/-- The reversed word. -/
lemma word_rev (h : ℝ) (f : Prescription V → ℝ) (S : Prescription V) (x a b : V) (c : Links V m)
    (K : Finset (Fin (m + 1))) :
    word h f S x b a (revLinks c) (K.image Fin.rev) = word h f S x a b c K := by
  rw [word, word, chain_rev, card_image_of_injective _ Fin.rev_injective]

end Peel

/-! ### Weights of words -/

section WordWeight

variable [Fintype V] {m : ℕ}

lemma weight_union_pair (h : ℝ) {S : Prescription V} {e : Sym2 V} (he : e ∉ S.free) :
    weight h (S ∪ pair e) = weight h S * (h / Fintype.card V) := by
  rw [weight_union (by simp) (by simpa using he)]
  simp [weight]

lemma weight_union_block (h : ℝ) {S : Prescription V} {b : Finset V} (hb : b ∉ S.blocks) :
    weight h (S ∪ block b) = weight h S * (Fintype.card V : ℝ)⁻¹ := by
  rw [weight_union (by simpa using hb) (by simp)]
  simp [weight]

/-- The number of different link blocks is the number of different links. -/
lemma card_linkBlocks {x : V} {c : Links V m} (hP : IsPacking (univ.image (linkBlock x c))) :
    (univ.image (linkBlock x c)).card = numLinks c := by
  have h1 : univ.image (linkBlock x c) = (univ.image (link c)).image
      fun e => insert x e.toFinset := by
    rw [image_image]
    refine image_congr fun i _ => ?_
    ext v
    simp [linkBlock, link]
  rw [h1, card_image_of_injOn, numLinks]
  intro e he e' he' hee
  obtain ⟨i, -, rfl⟩ := mem_image.1 he
  obtain ⟨j, -, rfl⟩ := mem_image.1 he'
  refine link_eq_of_share hP (u := (c i).1) (by simp [link]) ?_
  have h2 : (c i).1 ∈ insert x (link c j).toFinset := by
    rw [← show insert x (link c i).toFinset = insert x (link c j).toFinset from hee]; simp [link]
  obtain ⟨h3, -, -⟩ := ne_of_card_triple (hP.1 _ (mem_image_of_mem _ (mem_univ i)))
  rcases mem_insert.1 h2 with h4 | h4
  · exact absurd h4.symm h3
  · exact Sym2.mem_toFinset.1 h4

/-- The weight of a chain with repetitions: `r` different links and `t` different real steps. -/
lemma weight_union_chain_rep (h : ℝ) {S : Prescription V} {X : Finset V} {x a b : V}
    {c : Links V m} (hm : 0 < m) (hS : S.Within X) (hX : Fresh X c)
    (hP : IsPacking (univ.image (linkBlock x c))) (K : Finset (Fin (m + 1))) :
    weight h (S ∪ chain x a b c K) = weight h S *
      ((h / Fintype.card V) ^ numReal a b c K * ((Fintype.card V : ℝ)⁻¹) ^ numLinks c) := by
  rw [weight_union]
  · congr 1
    simp only [weight, chain]
    rw [card_linkBlocks hP, numReal]
  · rw [Finset.disjoint_left]
    intro B hB hB'
    obtain ⟨i, -, rfl⟩ := mem_image.1 hB'
    exact (hX i).1 (hS.1 _ hB _ (by simp [linkBlock]))
  · rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨i, -, rfl⟩ := mem_image.1 he'
    obtain ⟨v, hv, hv'⟩ := exists_fresh_mem_step (a := a) (b := b) hm hX i
    exact hv' (hS.2 _ he v hv)

/-- **The weight of one word** (the bound (4.14) before summation): with `r` different links, the
normalized weight is at most `N^{-2r} h^{-(ℓ-1-r)}`. -/
theorem word_weight_le {h : ℝ} (hh : 1 ≤ h) (hhN : h ≤ Fintype.card V) {S : Prescription V}
    {X : Finset V} {x a b : V} {c : Links V m} (hm : 0 < m) (hS : S.Within X) (hX : Fresh X c)
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (hP : IsPacking (univ.image (linkBlock x c)))
    (K : Finset (Fin (m + 1))) :
    (Fintype.card V : ℝ) * (((Fintype.card V : ℝ)⁻¹) ^ K.card * (h⁻¹) ^ (m + 1 - K.card)) *
        weight h (S ∪ chain x a b c K) ≤
      weight h S * ((((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c)) * (h⁻¹) ^ (m - numLinks c)) := by
  have hN : (0 : ℝ) < Fintype.card V := by linarith
  have hh0 : 0 < h := by linarith
  obtain ⟨z, ϰ, h1, h2, h3⟩ := repeat_exponents hP hX ha hb hab K
  have h4 := repeat_exponent hN.ne' hh0.ne' h1 h2 h3
  have h5 : m - numLinks c = ϰ := by omega
  rw [weight_union_chain_rep h hm hS hX hP K, h5]
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  set r := numLinks c
  set t := numReal a b c K
  have h6 : N⁻¹ ^ (ϰ - z) * h⁻¹ ^ z ≤ h⁻¹ ^ ϰ := by
    calc N⁻¹ ^ (ϰ - z) * h⁻¹ ^ z ≤ h⁻¹ ^ (ϰ - z) * h⁻¹ ^ z := by gcongr
      _ = h⁻¹ ^ ϰ := by rw [← pow_add, Nat.sub_add_cancel h3]
  have h7 : N ^ (2 * r) * N⁻¹ ^ (2 * r) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hN.ne', one_pow]
  calc N * (N⁻¹ ^ K.card * h⁻¹ ^ (m + 1 - K.card)) *
        (weight h S * ((h / N) ^ t * N⁻¹ ^ r))
      = weight h S * N⁻¹ ^ (2 * r) * (N * N ^ (2 * r) * ((h / N) ^ t * N⁻¹ ^ r) *
          (N⁻¹ ^ K.card * h⁻¹ ^ (m + 1 - K.card))) := by
        linear_combination (-(N * (N⁻¹ ^ K.card * h⁻¹ ^ (m + 1 - K.card)) *
          (weight h S * ((h / N) ^ t * N⁻¹ ^ r)))) * h7
    _ = weight h S * N⁻¹ ^ (2 * r) * (N⁻¹ ^ (ϰ - z) * h⁻¹ ^ z) := by rw [h4]
    _ ≤ weight h S * N⁻¹ ^ (2 * r) * h⁻¹ ^ ϰ := by
        have := weight_nonneg hh0.le S
        gcongr
    _ = _ := by ring

lemma size_chain_le (x a b : V) (c : Links V m) (K : Finset (Fin (m + 1))) :
    (chain x a b c K).size ≤ 2 * m + 1 := by
  have h1 : (chain x a b c K).blocks.card ≤ m := card_image_le.trans (by simp)
  have h2 : (chain x a b c K).free.card ≤ m + 1 := card_image_le.trans (by
    simpa using card_le_univ Kᶜ)
  rw [size]; omega

/-- A function on prescriptions that is supported on compatible ones and bounded by `D w`. -/
structure Dominated (F : SimpleGraph V) (h : ℝ) (B : ℕ) (f : Prescription V → ℝ) (D : ℝ) :
    Prop where
  zero : ∀ S, ¬Compatible F S → f S = 0
  bound : ∀ S, S.size ≤ B → |f S| ≤ D * weight h S

/-- The normalized word of a dominated function. -/
theorem Dominated.word_le {F : SimpleGraph V} {h : ℝ} {B : ℕ} {f : Prescription V → ℝ} {D : ℝ}
    (hf : Dominated F h B f D) (hD : 0 ≤ D) (hh : 1 ≤ h) (hhN : h ≤ Fintype.card V)
    {S : Prescription V} {X : Finset V} {x a b : V} {c : Links V m} (hm : 0 < m)
    (hB : S.size + 2 * m + 1 ≤ B) (hS : S.Within X)
    (hX : Fresh X c) (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (K : Finset (Fin (m + 1))) :
    |(Fintype.card V : ℝ) * word h f S x a b c K| ≤ D * weight h S *
      (((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) * (h⁻¹) ^ (m - numLinks c)) := by
  have hN : (0 : ℝ) < Fintype.card V := by linarith
  have hh0 : 0 < h := by linarith
  have hw := weight_nonneg hh0.le S
  by_cases hc : Compatible F (S ∪ chain x a b c K)
  · have h1 := word_weight_le hh hhN hm hS hX ha hb hab hc.right.packing K
    have h2 := hf.bound (S ∪ chain x a b c K)
      ((size_union_le _ _).trans (by have := size_chain_le x a b c K; omega))
    rw [word, ← mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = D * (Fintype.card V * (((Fintype.card V : ℝ)⁻¹) ^ K.card * (h⁻¹) ^ (m + 1 - K.card)) *
            weight h (S ∪ chain x a b c K)) := by ring
      _ ≤ D * _ := mul_le_mul_of_nonneg_left h1 hD
      _ = _ := by ring
  · rw [word, hf.zero _ hc, mul_zero, mul_zero, abs_zero]
    positivity

theorem Dominated.centred_le {F : SimpleGraph V} {h : ℝ} {B : ℕ} {f : Prescription V → ℝ} {D : ℝ}
    (hf : Dominated F h B f D) (hD : 0 ≤ D) (hh : 1 ≤ h) (hhN : h ≤ Fintype.card V)
    {S : Prescription V} {X : Finset V} {x a b : V} {c : Links V m} (hm : 0 < m)
    (hB : S.size + 2 * m + 1 ≤ B) (hS : S.Within X)
    (hX : Fresh X c) (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    |(Fintype.card V : ℝ) * centred h f S x a b c| ≤ 2 ^ (m + 1) * (D * weight h S *
      (((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) * (h⁻¹) ^ (m - numLinks c))) := by
  rw [centred, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ K ∈ (univ : Finset (Finset (Fin (m + 1)))),
      |(Fintype.card V : ℝ) * ((-1) ^ K.card * word h f S x a b c K)| ≤ D * weight h S *
        (((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) * (h⁻¹) ^ (m - numLinks c)) := by
    intro K _
    rw [mul_left_comm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hf.word_le hD hh hhN hm hB hS hX ha hb hab K
  refine (sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, card_univ, Fintype.card_finset, Fintype.card_fin]
  push_cast; ring

/-- Summation over all sequences: the factor `N^{-2r}` cancels the number of sequences with `r`
different links. -/
lemma sum_links_le (hN : (0 : ℝ) < Fintype.card V) (s : Finset (Links V m)) {g : ℕ → ℝ} {G : ℝ}
    (hG : 0 ≤ G) (hg : ∀ c ∈ s, g (numLinks c) ≤ G) :
    ∑ c ∈ s, ((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) * g (numLinks c) ≤
      (m + 1) * (2 * m) ^ m * G := by
  have h1 : ∑ c ∈ s, ((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) * g (numLinks c) ≤
      ∑ c : Links V m, ((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) * G := by
    refine (sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hg c hc) (by positivity)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  refine h1.trans ?_
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (m + 1)) (g := numLinks)
    fun c _ => mem_range.2 (Nat.lt_succ_of_le (numLinks_le c))]
  have h2 : ∀ r ∈ range (m + 1), ∑ c ∈ univ.filter (fun c : Links V m => numLinks c = r),
      ((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) * G ≤ (2 * m) ^ m * G := by
    intro r hr
    have h3 : ∀ c ∈ univ.filter (fun c : Links V m => numLinks c = r),
        ((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) * G = ((Fintype.card V : ℝ)⁻¹) ^ (2 * r) * G :=
      fun c hc => by rw [(mem_filter.1 hc).2]
    rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]
    have h4 : ((univ.filter fun c : Links V m => numLinks c = r).card : ℝ) ≤
        (2 * m) ^ m * Fintype.card V ^ (2 * r) := by
      have h5 : ((univ.filter fun c : Links V m => numLinks c = r).card : ℝ) ≤
          (2 * r) ^ m * Fintype.card V ^ (2 * r) := by exact_mod_cast card_seqs_links_le (V := V) r
      refine h5.trans ?_
      have h6 : (r : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hr)
      gcongr
    calc _ ≤ ((2 * m) ^ m * (Fintype.card V : ℝ) ^ (2 * r)) *
          (((Fintype.card V : ℝ)⁻¹) ^ (2 * r) * G) := by gcongr
      _ = (2 * m) ^ m * G * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)⁻¹) ^ (2 * r) := by
          rw [mul_pow]; ring
      _ = _ := by rw [mul_inv_cancel₀ hN.ne', one_pow, mul_one]
  refine (sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
  rw [card_range, nsmul_eq_mul]; push_cast; ring

/-- The constant of the sums over chains. -/
def chainConst (m : ℕ) : ℝ := 2 ^ (m + 1) * ((m + 1) * (2 * m) ^ m)

lemma chainConst_nonneg (m : ℕ) : 0 ≤ chainConst m := by unfold chainConst; positivity

/-- **Sequences with repeated points** contribute `O(1/h)` relative to the bound of `f`. -/
theorem Dominated.sumRep_le {F : SimpleGraph V} {h : ℝ} {B : ℕ} {f : Prescription V → ℝ} {D : ℝ}
    (hf : Dominated F h B f D) (hD : 0 ≤ D) (hh : 1 ≤ h) (hhN : h ≤ Fintype.card V)
    {S : Prescription V} {X : Finset V} {x a b : V} (hm : 0 < m)
    (hB : S.size + 2 * m + 1 ≤ B) (hS : S.Within X) (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    |(Fintype.card V : ℝ) * sumRep X (fun c : Links V m => centred h f S x a b c)| ≤
      chainConst m * (D * weight h S * h⁻¹) := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by linarith
  have hh0 : 0 < h := by linarith
  have hw := weight_nonneg hh0.le S
  rw [sumRep, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  -- a sequence with a repetition whose links do not form a packing contributes zero
  have h1 : ∀ c ∈ univ.filter (fun c : Links V m => Fresh X c ∧ ¬IsInj c),
      |(Fintype.card V : ℝ) * centred h f S x a b c| ≤ 2 ^ (m + 1) * (D * weight h S) *
        (((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) *
          if numLinks c = m then 0 else (h⁻¹) ^ (m - numLinks c)) := by
    intro c hc
    obtain ⟨hX, hinj⟩ := (mem_filter.1 hc).2
    by_cases hP : IsPacking (univ.image (linkBlock x c))
    · have h2 : numLinks c ≠ m := fun h3 => hinj ((numLinks_eq_iff hP).1 h3)
      simp only [h2, ite_false]
      refine (hf.centred_le hD hh hhN hm hB hS hX ha hb hab).trans (le_of_eq (by ring))
    · have h2 : centred h f S x a b c = 0 := by
        refine sum_eq_zero fun K _ => ?_
        rw [word, hf.zero _ fun hc' => hP hc'.right.packing, mul_zero, mul_zero]
      rw [h2, mul_zero, abs_zero]
      split_ifs <;> positivity
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  have h2 := sum_links_le hN (univ.filter fun c : Links V m => Fresh X c ∧ ¬IsInj c)
    (g := fun r => if r = m then 0 else (h⁻¹) ^ (m - r)) (G := h⁻¹) (by positivity) fun c _ => by
      by_cases hr : numLinks c = m
      · simp only [hr, ite_true]; positivity
      · simp only [hr, ite_false]
        have h3 := numLinks_le c
        have h4 : h⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh
        calc h⁻¹ ^ (m - numLinks c) ≤ h⁻¹ ^ 1 :=
              pow_le_pow_of_le_one (by positivity) h4 (by omega)
          _ = h⁻¹ := pow_one _
  calc _ ≤ 2 ^ (m + 1) * (D * weight h S) * ((m + 1) * (2 * m) ^ m * h⁻¹) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [chainConst]; ring

end WordWeight

/-! ### The hypotheses of the contraction -/

section Hyp

variable [Fintype V]

open Classical in
/-- The degree of `v` in the forbidden graph. -/
noncomputable def forbDeg (F : SimpleGraph V) (v : V) : ℕ := (univ.filter fun w => F.Adj v w).card

/-- The hypothesis (4.12) for prescriptions of size at most `B`: `|𝔡(𝒮)| ≤ D w(𝒮) δ`. -/
def ApproxLaw.BoundedDefect (A : ApproxLaw V) (B : ℕ) (D δ : ℝ) : Prop :=
  ∀ S, S.size ≤ B → |A.defect S| ≤ D * (weight A.h S * δ)

/-- **The hypotheses of the contraction**, shared by Section 4 (`F = ⊥`, main term `M̂`) and
Section 7 (general `F`, main term `M`). Here `m` is the number of links of the longer chain, so the
chains have `ℓ ∈ {m, m + 1}` free steps; `B` bounds the sizes of the prescriptions; `C` is the common
constant; `η` is the contraction factor and `ε` the error `ε_*` of the marginal relations.
Logarithmic factors are absorbed in `η` and `ε`. -/
structure ContractionHyp (A : ApproxLaw V) (d : V → ℕ) (m B : ℕ) (C η ε : ℝ) : Prop where
  one_le_C : 1 ≤ C
  one_le_h : 1 ≤ A.h
  h_le_card : A.h ≤ Fintype.card V
  inv_h_le : A.h⁻¹ ≤ η
  dens_le : A.h / Fintype.card V ≤ η
  eta_le_one : η ≤ 1
  eps_nonneg : 0 ≤ ε
  /-- the window (4.1), respectively (7.1) -/
  deg_close : ∀ v, |(d v : ℝ) - A.h| ≤ C * η * A.h
  /-- the maximum degree of the forbidden graph -/
  forb_le : ∀ v, (forbDeg A.F v : ℝ) ≤ C * η * Fintype.card V
  /-- incompatible prescriptions have probability and main term zero -/
  defect_zero : ∀ S, ¬Compatible A.F S → A.defect S = 0
  /-- the first marginal relation, (4.6) and (7.8) -/
  marg_free : ∀ S, S.size ≤ B → ∀ i, |∑ j ∈ newNeighbours S i, A.defect (S ∪ pair s(i, j)) -
    ((d i : ℝ) - S.fdeg i) * A.defect S| ≤ C * (A.h * (weight A.h S * ε))
  /-- the second marginal relation, (4.7) and (7.9) -/
  marg_block : ∀ S, S.size ≤ B → ∀ i j, i ≠ j → s(i, j) ∉ S.pairs → ¬A.F.Adj i j →
    |∑ l ∈ newThirds S i j, A.defect (S ∪ block {i, j, l}) -
      (A.defect S - A.defect (S ∪ pair s(i, j)))| ≤ C * (weight A.h S * ε)
  /-- the unrestricted centred sum of the probabilities, see `centred_prob_bound` -/
  centred_P : ∀ n, 0 < n → n ≤ m → m ≤ n + 1 → ∀ (S : Prescription V) (X : Finset V) (x a b : V),
    S.size + 2 * n + 1 ≤ B → S.Within X → x ∈ X → a ∈ X → b ∈ X → x ≠ a → x ≠ b → a ≠ b →
    |(Fintype.card V : ℝ) * sumUnr X (fun c : Links V n => centred A.h A.P S x a b c)| ≤
      C * (weight A.h S * ε)
  /-- the unrestricted centred sum of the main term, see `centred_main_bound` -/
  centred_M : ∀ n, 0 < n → n ≤ m → m ≤ n + 1 → ∀ (S : Prescription V) (X : Finset V) (x a b : V),
    S.size + 2 * n + 1 ≤ B → S.Within X → x ∈ X → a ∈ X → b ∈ X → x ≠ a → x ≠ b → a ≠ b →
    |(Fintype.card V : ℝ) * sumUnr X (fun c : Links V n => centred A.h A.M S x a b c)| ≤
      C * (weight A.h S * ε)

variable {A : ApproxLaw V} {d : V → ℕ} {m B : ℕ} {C η ε δ : ℝ}

lemma ContractionHyp.eta_nonneg (H : ContractionHyp A d m B C η ε) : 0 ≤ η :=
  (inv_nonneg.2 (zero_le_one.trans H.one_le_h)).trans H.inv_h_le

lemma ContractionHyp.card_pos (H : ContractionHyp A d m B C η ε) : (0 : ℝ) < Fintype.card V := by
  linarith [H.one_le_h, H.h_le_card]

/-- The hypotheses are monotone in the constant. -/
lemma ContractionHyp.mono (H : ContractionHyp A d m B C η ε) {C' : ℝ} (hC : C ≤ C') :
    ContractionHyp A d m B C' η ε := by
  have hη := H.eta_nonneg
  have hh : 0 ≤ A.h := zero_le_one.trans H.one_le_h
  have hN := H.card_pos.le
  have hε := H.eps_nonneg
  have hw : ∀ S : Prescription V, 0 ≤ weight A.h S := fun S => weight_nonneg hh S
  exact
  { H with
    one_le_C := H.one_le_C.trans hC
    deg_close := fun v => (H.deg_close v).trans (by gcongr)
    forb_le := fun v => (H.forb_le v).trans (by gcongr)
    marg_free := fun S hS i => (H.marg_free S hS i).trans (by have := hw S; gcongr)
    marg_block := fun S hS i j h1 h2 h3 =>
      (H.marg_block S hS i j h1 h2 h3).trans (by have := hw S; gcongr)
    centred_P := fun n h0 h1 h2 S X x a b h3 h4 h5 h6 h7 h8 h9 h10 =>
      (H.centred_P n h0 h1 h2 S X x a b h3 h4 h5 h6 h7 h8 h9 h10).trans (by have := hw S; gcongr)
    centred_M := fun n h0 h1 h2 S X x a b h3 h4 h5 h6 h7 h8 h9 h10 =>
      (H.centred_M n h0 h1 h2 S X x a b h3 h4 h5 h6 h7 h8 h9 h10).trans (by have := hw S; gcongr) }

lemma ApproxLaw.BoundedDefect.mono {D D' : ℝ} (hD : A.BoundedDefect B D δ) (h : D ≤ D')
    (hh : 0 ≤ A.h) (hδ : 0 ≤ δ) : A.BoundedDefect B D' δ := fun S hS => by
  have := weight_nonneg hh S
  exact (hD S hS).trans (by gcongr)

/-- The crude bound of Lemma 4.6 is the hypothesis (4.12) with `δ = 1`. -/
lemma ApproxLaw.boundedDefect_of_crude {D D' : ℝ} (hP : ∀ S, S.size ≤ B → |A.P S| ≤ D * weight A.h S)
    (hM : ∀ S, S.size ≤ B → |A.M S| ≤ D' * weight A.h S) : A.BoundedDefect B (D + D') 1 :=
  fun S hS => by
    have h1 := hP S hS
    have h2 := hM S hS
    rw [ApproxLaw.defect, mul_one, add_mul]
    exact (abs_sub _ _).trans (add_le_add h1 h2)

/-! ### Summation over one fresh point

In this section `e = η δ + ε`. -/

section Calculus

variable (H : ContractionHyp A d m B C η ε) (hD : A.BoundedDefect B C δ) (hδ : 0 ≤ δ)

include H hδ

lemma eta_mul_le : η * δ ≤ η * δ + ε ∧ 0 ≤ η * δ + ε ∧ ε ≤ η * δ + ε := by
  have h1 := mul_nonneg H.eta_nonneg hδ
  have h2 := H.eps_nonneg
  exact ⟨by linarith, by linarith, by linarith⟩

lemma inv_card_le : (Fintype.card V : ℝ)⁻¹ ≤ η := by
  refine le_trans ?_ H.dens_le
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right H.one_le_h H.card_pos.le

include hD

lemma abs_defect_pair_le {S : Prescription V} {e : Sym2 V} (hB : S.size + 1 ≤ B) (he : e ∉ S.free) :
    |A.defect (S ∪ pair e)| ≤ C * (weight A.h S * (η * δ + ε)) := by
  have h1 := hD (S ∪ pair e) ((size_union_le _ _).trans (by simpa using hB))
  rw [weight_union_pair _ he] at h1
  have hw := weight_nonneg (zero_le_one.trans H.one_le_h) S
  have hC := zero_le_one.trans H.one_le_C
  refine h1.trans ?_
  rw [mul_assoc]
  have h2 : A.h / Fintype.card V * δ ≤ η * δ + ε :=
    (mul_le_mul_of_nonneg_right H.dens_le hδ).trans (eta_mul_le H hδ).1
  gcongr

lemma abs_defect_block_le {S : Prescription V} {b : Finset V} (hB : S.size + 1 ≤ B)
    (hb : b ∉ S.blocks) : |A.defect (S ∪ block b)| ≤ C * (weight A.h S * (η * δ + ε)) := by
  have h1 := hD (S ∪ block b) ((size_union_le _ _).trans (by simpa using hB))
  rw [weight_union_block _ hb] at h1
  have hw := weight_nonneg (zero_le_one.trans H.one_le_h) S
  have hC := zero_le_one.trans H.one_le_C
  refine h1.trans ?_
  rw [mul_assoc]
  have h2 : (Fintype.card V : ℝ)⁻¹ * δ ≤ η * δ + ε :=
    (mul_le_mul_of_nonneg_right (inv_card_le H hδ) hδ).trans (eta_mul_le H hδ).1
  gcongr

/-- **A free step with retained point `i`:** the sum over the fresh points is `h 𝔡(𝒮)`. -/
theorem sum_free_fresh {S : Prescription V} {Y : Finset V} {κ : ℝ} {i : V} (hB : S.size + 1 ≤ B)
    (hS : S.Within Y) (hi : i ∈ Y) (hκ : (Y.card : ℝ) ≤ κ) :
    |∑ p ∈ Yᶜ, A.defect (S ∪ pair s(i, p)) - A.h * A.defect S| ≤
      C * (κ + C + B + 1) * (A.h * (weight A.h S * (η * δ + ε))) := by
  have hh1 := H.one_le_h
  have hh : 0 ≤ A.h := zero_le_one.trans hh1
  have hw := weight_nonneg hh S
  have hC := zero_le_one.trans H.one_le_C
  obtain ⟨he1, he0, he2⟩ := eta_mul_le H hδ
  have hκ0 : 0 ≤ κ := (Nat.cast_nonneg _).trans hκ
  have hsub : Yᶜ ⊆ newNeighbours S i := fun p hp => by
    rw [mem_compl] at hp
    exact mem_filter.2 ⟨mem_univ _, fun h => hp (h ▸ hi), fun h =>
      hp (hS.mem_of_mem_pairs h (Sym2.mem_mk_right _ _))⟩
  have h1 := sum_sdiff hsub (f := fun p => A.defect (S ∪ pair s(i, p)))
  have h2 : |∑ p ∈ newNeighbours S i \ Yᶜ, A.defect (S ∪ pair s(i, p))| ≤
      κ * (C * (weight A.h S * (η * δ + ε))) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
      (C * (weight A.h S * (η * δ + ε))) fun p hp => ?_).trans ?_)
    · exact abs_defect_pair_le H hD hδ hB fun h =>
        (mem_filter.1 (mem_sdiff.1 hp).1).2.2 (mem_pairs.2 (Or.inl h))
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hκ) (by positivity)
      exact_mod_cast card_le_card fun p hp => by
        have := (mem_sdiff.1 hp).2
        rwa [mem_compl, not_not] at this
  have h3 := H.marg_free S (by omega) i
  have h4 : |((d i : ℝ) - S.fdeg i) - A.h| ≤ (C + B) * (η * A.h) := by
    have h5 := H.deg_close i
    have h6 : (S.fdeg i : ℝ) ≤ B := by
      have : S.fdeg i ≤ S.free.card := card_filter_le _ _
      have : S.fdeg i ≤ B := by rw [size] at hB; omega
      exact_mod_cast this
    have h7 : 1 ≤ η * A.h := by
      have := mul_le_mul_of_nonneg_right H.inv_h_le hh
      rwa [inv_mul_cancel₀ (by linarith)] at this
    have h8 : (B : ℝ) ≤ B * (η * A.h) := le_mul_of_one_le_right (Nat.cast_nonneg _) h7
    have h9 : (0 : ℝ) ≤ S.fdeg i := Nat.cast_nonneg _
    rw [abs_le] at h5 ⊢
    constructor <;> nlinarith [h5.1, h5.2]
  have h5 : |(((d i : ℝ) - S.fdeg i) - A.h) * A.defect S| ≤
      C * (C + B) * (A.h * (weight A.h S * (η * δ + ε))) := by
    rw [abs_mul]
    calc _ ≤ ((C + B) * (η * A.h)) * (C * (weight A.h S * δ)) :=
          mul_le_mul h4 (hD S (by omega)) (abs_nonneg _) (by have := H.eta_nonneg; positivity)
      _ = C * (C + B) * (A.h * (weight A.h S * (η * δ))) := by ring
      _ ≤ _ := by gcongr
  have h6 : κ * (C * (weight A.h S * (η * δ + ε))) ≤
      C * κ * (A.h * (weight A.h S * (η * δ + ε))) := by
    have : weight A.h S * (η * δ + ε) ≤ A.h * (weight A.h S * (η * δ + ε)) :=
      le_mul_of_one_le_left (by positivity) hh1
    calc _ = C * κ * (weight A.h S * (η * δ + ε)) := by ring
      _ ≤ _ := by gcongr
  have h7 : C * (A.h * (weight A.h S * ε)) ≤ C * (A.h * (weight A.h S * (η * δ + ε))) := by gcongr
  have h8 : ∑ p ∈ Yᶜ, A.defect (S ∪ pair s(i, p)) - A.h * A.defect S =
      (∑ j ∈ newNeighbours S i, A.defect (S ∪ pair s(i, j)) -
        ((d i : ℝ) - S.fdeg i) * A.defect S) + (((d i : ℝ) - S.fdeg i) - A.h) * A.defect S -
        ∑ p ∈ newNeighbours S i \ Yᶜ, A.defect (S ∪ pair s(i, p)) := by rw [← h1]; ring
  rw [h8]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  nlinarith [h2, h3, h5, h6, h7]

/-- **A link with retained point `j`:** the sum over the fresh points is `𝔡(𝒮)`. -/
theorem sum_block_fresh {S : Prescription V} {Y : Finset V} {κ : ℝ} {i j : V} (hB : S.size + 1 ≤ B)
    (hS : S.Within Y) (hi : i ∈ Y) (hj : j ∈ Y) (hij : i ≠ j) (hp : s(i, j) ∉ S.pairs)
    (hF : ¬A.F.Adj i j) (hκ : (Y.card : ℝ) ≤ κ) :
    |∑ l ∈ Yᶜ, A.defect (S ∪ block {i, j, l}) - A.defect S| ≤
      C * (κ + 2) * (weight A.h S * (η * δ + ε)) := by
  have hh : 0 ≤ A.h := zero_le_one.trans H.one_le_h
  have hw := weight_nonneg hh S
  have hC := zero_le_one.trans H.one_le_C
  obtain ⟨he1, he0, he2⟩ := eta_mul_le H hδ
  have hκ0 : 0 ≤ κ := (Nat.cast_nonneg _).trans hκ
  have hsub : Yᶜ ⊆ newThirds S i j := fun l hl => by
    rw [mem_compl] at hl
    exact mem_filter.2 ⟨mem_univ _, fun h => hl (h ▸ hi), fun h => hl (h ▸ hj),
      fun h => hl (hS.mem_of_mem_pairs h (Sym2.mem_mk_right _ _)),
      fun h => hl (hS.mem_of_mem_pairs h (Sym2.mem_mk_right _ _))⟩
  have h1 := sum_sdiff hsub (f := fun l => A.defect (S ∪ block {i, j, l}))
  have hnb : ∀ l, ({i, j, l} : Finset V) ∉ S.blocks := fun l h =>
    hp (mem_pairs.2 (Or.inr (mem_blockPairs.2 ⟨hij, _, h, by simp, by simp⟩)))
  have h2 : |∑ l ∈ newThirds S i j \ Yᶜ, A.defect (S ∪ block {i, j, l})| ≤
      κ * (C * (weight A.h S * (η * δ + ε))) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
      (C * (weight A.h S * (η * δ + ε))) fun l _ => ?_).trans ?_)
    · exact abs_defect_block_le H hD hδ hB (hnb l)
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hκ) (by positivity)
      exact_mod_cast card_le_card fun p hp => by
        have := (mem_sdiff.1 hp).2
        rwa [mem_compl, not_not] at this
  have h3 := H.marg_block S (by omega) i j hij hp hF
  have h4 := abs_defect_pair_le H hD hδ hB fun h => hp (mem_pairs.2 (Or.inl h))
  have h5 : C * (weight A.h S * ε) ≤ C * (weight A.h S * (η * δ + ε)) := by gcongr
  have h6 : ∑ l ∈ Yᶜ, A.defect (S ∪ block {i, j, l}) - A.defect S =
      (∑ l ∈ newThirds S i j, A.defect (S ∪ block {i, j, l}) -
        (A.defect S - A.defect (S ∪ pair s(i, j)))) - A.defect (S ∪ pair s(i, j)) -
        ∑ l ∈ newThirds S i j \ Yᶜ, A.defect (S ∪ block {i, j, l}) := by rw [← h1]; ring
  rw [h6]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  nlinarith [h2, h3, h4, h5]

omit hD hδ in
/-- A link on a forbidden pair contributes zero. -/
lemma defect_block_forb {S : Prescription V} {i j l : V} (hF : A.F.Adj i j) :
    A.defect (S ∪ block {i, j, l}) = 0 :=
  H.defect_zero _ fun hc => hc.avoids i j (mem_pairs.2 (Or.inr
    (mem_blockPairs.2 ⟨hF.ne, _, mem_union_right _ (mem_singleton_self _), by simp, by simp⟩))) hF

/-- **Links with a fresh retained point `p`,** summed over `p`. The points `p` with `xp ∈ F`
contribute zero instead of the main term; there are `O(η N)` of them. -/
theorem sum_link_fresh {T : V → Prescription V} {Y : Finset V} {κ W : ℝ} {x : V} (hx : x ∈ Y)
    (hW : 0 ≤ W) (hT : ∀ p ∈ Yᶜ, (T p).size + 1 ≤ B ∧ (T p).Within (insert p Y) ∧
      s(x, p) ∉ (T p).pairs ∧ weight A.h (T p) = W) (hκ : (Y.card : ℝ) + 1 ≤ κ) :
    |∑ p ∈ Yᶜ, (∑ q ∈ (insert p Y)ᶜ, A.defect (T p ∪ block {x, p, q}) - A.defect (T p))| ≤
      C * (κ + 2 + C) * (Fintype.card V * (W * (η * δ + ε))) := by
  classical
  have hC := zero_le_one.trans H.one_le_C
  obtain ⟨he1, he0, he2⟩ := eta_mul_le H hδ
  have hN := H.card_pos
  have hη := H.eta_nonneg
  have hκ0 : 0 ≤ κ := by have : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _; linarith
  have key : ∀ p ∈ Yᶜ, |∑ q ∈ (insert p Y)ᶜ, A.defect (T p ∪ block {x, p, q}) - A.defect (T p)| ≤
      C * (κ + 2) * (W * (η * δ + ε)) + if A.F.Adj x p then C * (W * δ) else 0 := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hT p hp
    have hxp : x ≠ p := fun h => mem_compl.1 hp (h ▸ hx)
    by_cases hF : A.F.Adj x p
    · rw [sum_eq_zero fun q _ => defect_block_forb H hF, zero_sub, abs_neg]
      simp only [hF, ite_true]
      have h5 := hD (T p) (by omega)
      rw [h4] at h5
      have : 0 ≤ C * (κ + 2) * (W * (η * δ + ε)) := by positivity
      linarith
    · simp only [hF, ite_false, add_zero]
      have h5 := sum_block_fresh H hD hδ (κ := κ) h1 h2 (mem_insert_of_mem hx) (mem_insert_self _ _)
        hxp h3 hF (le_trans (by exact_mod_cast card_insert_le _ _) hκ)
      rwa [h4] at h5
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum key).trans ?_)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
  have h1 : ((Yᶜ).card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  have h2 : ((Yᶜ.filter fun p => A.F.Adj x p).card : ℝ) ≤ C * η * Fintype.card V := by
    refine le_trans ?_ (H.forb_le x)
    rw [forbDeg]
    exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
  calc _ ≤ Fintype.card V * (C * (κ + 2) * (W * (η * δ + ε))) +
        C * η * Fintype.card V * (C * (W * δ)) := by gcongr
    _ = C * (κ + 2) * (Fintype.card V * (W * (η * δ + ε))) +
        C * C * (Fintype.card V * (W * (η * δ))) := by ring
    _ ≤ C * (κ + 2) * (Fintype.card V * (W * (η * δ + ε))) +
        C * C * (Fintype.card V * (W * (η * δ + ε))) := by gcongr
    _ = _ := by ring

/-! ### Words with a dummy step -/

/-- The constant for one link of a word. -/
def peelConst (C κ : ℝ) (B : ℕ) : ℝ := C * (κ + 2 + C) + C * (κ + C + B + 1)

/-- One step and one link: the normalized sum over the first link is `𝔡(𝒮)`. -/
theorem sum_first_link {n : ℕ} {S : Prescription V} {Y : Finset V} {κ : ℝ} {x a : V}
    (K : Finset (Fin (n + 2))) (hB : S.size + 2 ≤ B) (hS : S.Within Y) (hx : x ∈ Y) (ha : a ∈ Y)
    (hxa : x ≠ a) (hκ : (Y.card : ℝ) + 1 ≤ κ) :
    |(if 0 ∈ K then (Fintype.card V : ℝ)⁻¹ else A.h⁻¹) * ∑ p ∈ Yᶜ, ∑ q ∈ (insert p Y)ᶜ,
      A.defect (S ∪ firstStep a p K ∪ block {x, p, q}) - A.defect S| ≤
      peelConst C κ B * (weight A.h S * (η * δ + ε)) := by
  have hh0 : 0 < A.h := zero_lt_one.trans_le H.one_le_h
  have hw := weight_nonneg hh0.le S
  have hC := zero_le_one.trans H.one_le_C
  obtain ⟨he1, he0, he2⟩ := eta_mul_le H hδ
  have hN := H.card_pos
  have hκ0 : 0 ≤ κ := by have : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _; linarith
  have hBr : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hfresh : ∀ p ∈ Yᶜ, s(x, p) ∉ S.pairs := fun p hp h =>
    mem_compl.1 hp (hS.mem_of_mem_pairs h (Sym2.mem_mk_right _ _))
  by_cases h0 : 0 ∈ K
  · simp only [h0, ite_true, firstStep, union_empty']
    have h1 := sum_link_fresh H hD hδ (T := fun _ => S) hx hw (fun p hp => ⟨by omega,
      hS.mono (subset_insert _ _), hfresh p hp, rfl⟩) hκ
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_compl,
      Nat.cast_sub (card_le_univ Y)] at h1
    have h2 : |(Fintype.card V : ℝ)⁻¹ * (Y.card * A.defect S)| ≤
        C * κ * (weight A.h S * (η * δ + ε)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hN.le), abs_of_nonneg (Nat.cast_nonneg _)]
      have h3 := hD S (by omega)
      calc _ ≤ η * (κ * (C * (weight A.h S * δ))) := by
            have := inv_card_le H hδ
            have : (Y.card : ℝ) ≤ κ := by linarith
            have := H.eta_nonneg
            gcongr
        _ = C * κ * (weight A.h S * (η * δ)) := by ring
        _ ≤ _ := by gcongr
    have h3 : (Fintype.card V : ℝ)⁻¹ * ∑ p ∈ Yᶜ, ∑ q ∈ (insert p Y)ᶜ,
        A.defect (S ∪ block {x, p, q}) - A.defect S = (Fintype.card V : ℝ)⁻¹ *
          (∑ p ∈ Yᶜ, ∑ q ∈ (insert p Y)ᶜ, A.defect (S ∪ block {x, p, q}) -
            ((Fintype.card V : ℝ) - Y.card) * A.defect S) -
          (Fintype.card V : ℝ)⁻¹ * (Y.card * A.defect S) := by
      field_simp; ring
    rw [h3]
    refine (abs_sub _ _).trans ?_
    have h4 : |(Fintype.card V : ℝ)⁻¹ * (∑ p ∈ Yᶜ, ∑ q ∈ (insert p Y)ᶜ,
        A.defect (S ∪ block {x, p, q}) - ((Fintype.card V : ℝ) - Y.card) * A.defect S)| ≤
        C * (κ + 2 + C) * (weight A.h S * (η * δ + ε)) := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hN.le)]
      calc _ ≤ (Fintype.card V : ℝ)⁻¹ * _ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hN.le)
        _ = _ := by field_simp
    have h5 : 0 ≤ C * (C + B + 1) * (weight A.h S * (η * δ + ε)) := by positivity
    rw [peelConst]
    nlinarith [h2, h4, h5]
  · simp only [h0, ite_false, firstStep]
    have hnf : ∀ p ∈ Yᶜ, s(a, p) ∉ S.free := fun p hp h =>
      mem_compl.1 hp (hS.2 _ h _ (Sym2.mem_mk_right _ _))
    have h1 := sum_link_fresh H hD hδ (T := fun p => S ∪ pair s(a, p)) (Y := Y)
      (W := weight A.h S * (A.h / Fintype.card V)) hx (by positivity) (fun p hp => ⟨?_, ?_, ?_,
        weight_union_pair _ (hnf p hp)⟩) hκ
    · have h2 := sum_free_fresh H hD hδ (by omega) hS ha (κ := κ) (by linarith)
      rw [sum_sub_distrib] at h1
      have h3 : A.h⁻¹ * ∑ p ∈ Yᶜ, ∑ q ∈ (insert p Y)ᶜ,
          A.defect (S ∪ pair s(a, p) ∪ block {x, p, q}) - A.defect S = A.h⁻¹ *
            (∑ p ∈ Yᶜ, ∑ q ∈ (insert p Y)ᶜ, A.defect (S ∪ pair s(a, p) ∪ block {x, p, q}) -
              ∑ p ∈ Yᶜ, A.defect (S ∪ pair s(a, p))) +
            A.h⁻¹ * (∑ p ∈ Yᶜ, A.defect (S ∪ pair s(a, p)) - A.h * A.defect S) := by
        field_simp; ring
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hh0.le), peelConst, add_mul]
      refine add_le_add ?_ ?_
      · calc _ ≤ A.h⁻¹ * _ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hh0.le)
          _ = _ := by field_simp
      · calc _ ≤ A.h⁻¹ * _ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hh0.le)
          _ = _ := by field_simp
    · have := size_union_le S (pair s(a, p))
      simp only [size_pair] at this
      omega
    · exact (hS.mono (subset_insert _ _)).union (within_pair (mem_insert_of_mem ha)
        (mem_insert_self _ _))
    · rw [pairs_union, mem_union, not_or]
      refine ⟨hfresh p hp, fun h => ?_⟩
      have h2 : s(x, p) = s(a, p) := by simpa [mem_pairs, blockPairs] using h
      rcases Sym2.eq_iff.1 h2 with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact hxa h3
      · exact mem_compl.1 hp (h3 ▸ hx)

/-- **Words with a dummy step** (the first claim in the proofs of Propositions 4.7 and 7.4). For a
nonempty set `K` of dummy steps, the normalized sum of the word over the injective chains is
`𝔡(𝒮) + O(w(𝒮) (η δ + ε))`. The proof peels off the links one after another; the cut is at a dummy
step, and the chain is reversed when the only dummy step is the first one. -/
theorem dummy_words {κ : ℝ} : ∀ (n : ℕ) (S : Prescription V) (Y : Finset V) (x a b : V)
    (K : Finset (Fin (n + 1))), K.Nonempty → S.size + 2 * n + 2 ≤ B → S.Within Y → x ∈ Y → a ∈ Y →
    b ∈ Y → x ≠ a → x ≠ b → (Y.card : ℝ) + 2 * n ≤ κ →
    |(Fintype.card V : ℝ) * sumInj Y (fun c : Links V n => word A.h A.defect S x a b c K) -
      A.defect S| ≤ n * peelConst C κ B * (weight A.h S * (η * δ + ε)) := by
  have hh0 : 0 < A.h := zero_lt_one.trans_le H.one_le_h
  have hC := zero_le_one.trans H.one_le_C
  obtain ⟨he1, he0, he2⟩ := eta_mul_le H hδ
  have hN := H.card_pos
  have hBr : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  intro n
  induction n with
  | zero =>
    intro S Y x a b K hK _ _ _ _ _ _ _ _
    have hK' : K = univ := by
      obtain ⟨i, hi⟩ := hK
      refine eq_univ_iff_forall.2 fun j => ?_
      rwa [show j = i from Fin.ext (by omega)]
    have h1 : ∀ c : Links V 0, word A.h A.defect S x a b c K =
        (Fintype.card V : ℝ)⁻¹ * A.defect S := by
      intro c
      have h2 : chain x a b c K = ∅ := by
        rw [hK']
        ext z <;> simp [chain]
      rw [word, h2, union_empty', hK']; simp
    have h2 : sumInj Y (fun c : Links V 0 => word A.h A.defect S x a b c K) =
        (Fintype.card V : ℝ)⁻¹ * A.defect S := by
      classical
      have h3 : (univ.filter fun c : Links V 0 => Fresh Y c ∧ IsInj c) = univ := by
        ext c
        simp only [mem_filter, mem_univ, true_and, iff_true]
        exact ⟨fun i => i.elim0, fun p => p.1.elim0⟩
      rw [sumInj]
      simp only [h1]
      rw [sum_const, nsmul_eq_mul]
      have h4 : (univ.filter fun c : Links V 0 => Fresh Y c ∧ IsInj c).card = 1 := by
        rw [h3]; simp
      have h5 : ((univ.filter fun c : Links V 0 => Fresh Y c ∧ IsInj c).card : ℝ) = 1 := by
        exact_mod_cast h4
      convert one_mul _
    rw [h2, mul_inv_cancel_left₀ hN.ne', sub_self, abs_zero]
    simp
  | succ n ih =>
    have key : ∀ (S : Prescription V) (Y : Finset V) (x a b : V) (K : Finset (Fin (n + 2))),
        (∃ i, i ≠ 0 ∧ i ∈ K) → S.size + 2 * (n + 1) + 2 ≤ B → S.Within Y → x ∈ Y → a ∈ Y → b ∈ Y →
        x ≠ a → x ≠ b → (Y.card : ℝ) + 2 * (n + 1) ≤ κ →
        |(Fintype.card V : ℝ) *
          sumInj Y (fun c : Links V (n + 1) => word A.h A.defect S x a b c K) - A.defect S| ≤
          (n + 1) * peelConst C κ B * (weight A.h S * (η * δ + ε)) := by
      intro S Y x a b K hK hB hS hx ha hb hxa hxb hκ
      have hw := weight_nonneg hh0.le S
      have hκ0 : 0 ≤ κ := by
        have h1 : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        linarith
      have hpc : 0 ≤ peelConst C κ B := by unfold peelConst; positivity
      set φ : ℝ := if 0 ∈ K then (Fintype.card V : ℝ)⁻¹ else A.h⁻¹ with hφ
      have hφ0 : 0 ≤ φ := by rw [hφ]; split_ifs <;> positivity
      -- the weight of the first step
      set W : ℝ := if 0 ∈ K then weight A.h S else weight A.h S * (A.h / Fintype.card V) with hWdef
      have hW0 : 0 ≤ W := by rw [hWdef]; split_ifs <;> positivity
      have hφW : φ * (Fintype.card V * W) = weight A.h S := by
        rw [hφ, hWdef]; split_ifs <;> field_simp
      have hK' : (tailSet K).Nonempty := by
        obtain ⟨i, hi0, hi⟩ := hK
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi0
        exact ⟨j, mem_tailSet.2 hi⟩
      have hstep : ∀ p ∈ Yᶜ, ∀ q ∈ (insert p Y)ᶜ,
          |(Fintype.card V : ℝ) * sumInj (insert q (insert p Y)) (fun c : Links V n =>
              word A.h A.defect (S ∪ firstStep a p K ∪ block {x, p, q}) x q b c (tailSet K)) -
            A.defect (S ∪ firstStep a p K ∪ block {x, p, q})| ≤
          n * peelConst C κ B * (W * (Fintype.card V : ℝ)⁻¹ * (η * δ + ε)) := by
        intro p hp q hq
        have hpY := mem_compl.1 hp
        have hqY := mem_compl.1 hq
        have hfs : (firstStep a p K).Within (insert p Y) := by
          unfold firstStep
          split_ifs
          · exact within_empty _
          · exact within_pair (mem_insert_of_mem ha) (mem_insert_self _ _)
        have hfsz : (firstStep a p K).size ≤ 1 := by unfold firstStep; split_ifs <;> simp
        have hwt : weight A.h (S ∪ firstStep a p K ∪ block {x, p, q}) =
            W * (Fintype.card V : ℝ)⁻¹ := by
          rw [weight_union_block]
          · congr 1
            rw [hWdef, firstStep]
            split_ifs
            · rw [union_empty']
            · exact weight_union_pair _ fun h => hpY (hS.2 _ h _ (Sym2.mem_mk_right _ _))
          · have hbe : (firstStep a p K).blocks = ∅ := by unfold firstStep; split_ifs <;> rfl
            rw [blocks_union, hbe, union_empty]
            exact fun h => hpY (hS.1 _ h _ (by simp))
        have h1 := ih (S ∪ firstStep a p K ∪ block {x, p, q}) (insert q (insert p Y)) x q b
          (tailSet K) hK' ?_ ?_ (by simp [hx]) (mem_insert_self _ _) (by simp [hb])
          (fun h => hqY (by rw [← h]; simp [hx])) hxb ?_
        · rwa [hwt] at h1
        · have h2 := size_union_le (S ∪ firstStep a p K) (block {x, p, q})
          have h3 := size_union_le S (firstStep a p K)
          rw [size_block] at h2
          omega
        · refine (((hS.mono (subset_insert _ _)).union hfs).mono (subset_insert _ _)).union
            (within_block (by simp [hx]) (by simp) (by simp))
        · have h2 := card_insert_le q (insert p Y)
          have h3 := card_insert_le p Y
          have h4 : ((insert q (insert p Y)).card : ℝ) ≤ Y.card + 2 := by
            exact_mod_cast (by omega : (insert q (insert p Y)).card ≤ Y.card + 2)
          linarith
      have hfirst := sum_first_link H hD hδ (κ := κ) K (by omega) hS hx ha hxa (by
        have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        linarith)
      rw [← hφ] at hfirst
      have hsum : (Fintype.card V : ℝ) *
          sumInj Y (fun c : Links V (n + 1) => word A.h A.defect S x a b c K) - A.defect S =
          φ * ∑ p ∈ Yᶜ, ∑ q ∈ (insert p Y)ᶜ, ((Fintype.card V : ℝ) *
            sumInj (insert q (insert p Y)) (fun c : Links V n =>
              word A.h A.defect (S ∪ firstStep a p K ∪ block {x, p, q}) x q b c (tailSet K)) -
            A.defect (S ∪ firstStep a p K ∪ block {x, p, q})) +
          (φ * ∑ p ∈ Yᶜ, ∑ q ∈ (insert p Y)ᶜ,
            A.defect (S ∪ firstStep a p K ∪ block {x, p, q}) - A.defect S) := by
        rw [sumInj_cons]
        simp only [word_cons, sumInj_const_mul, sum_sub_distrib, ← mul_sum]
        rw [← hφ]
        ring
      rw [hsum]
      refine (abs_add_le _ _).trans ?_
      have h1 : |φ * ∑ p ∈ Yᶜ, ∑ q ∈ (insert p Y)ᶜ, ((Fintype.card V : ℝ) *
            sumInj (insert q (insert p Y)) (fun c : Links V n =>
              word A.h A.defect (S ∪ firstStep a p K ∪ block {x, p, q}) x q b c (tailSet K)) -
            A.defect (S ∪ firstStep a p K ∪ block {x, p, q}))| ≤
          n * peelConst C κ B * (weight A.h S * (η * δ + ε)) := by
        rw [abs_mul, abs_of_nonneg hφ0]
        have hcard : ∀ Z : Finset V, ((Zᶜ).card : ℝ) ≤ Fintype.card V := fun Z => by
          exact_mod_cast card_le_univ _
        have h2 : ∀ p ∈ Yᶜ, |∑ q ∈ (insert p Y)ᶜ, ((Fintype.card V : ℝ) *
            sumInj (insert q (insert p Y)) (fun c : Links V n =>
              word A.h A.defect (S ∪ firstStep a p K ∪ block {x, p, q}) x q b c (tailSet K)) -
            A.defect (S ∪ firstStep a p K ∪ block {x, p, q}))| ≤
            n * peelConst C κ B * (W * (η * δ + ε)) := by
          intro p hp
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ (hstep p hp)).trans ?_)
          rw [nsmul_eq_mul]
          calc _ ≤ (Fintype.card V : ℝ) *
                (n * peelConst C κ B * (W * (Fintype.card V : ℝ)⁻¹ * (η * δ + ε))) :=
                mul_le_mul_of_nonneg_right (hcard _) (by positivity)
            _ = _ := by field_simp
        calc _ ≤ φ * (Fintype.card V * (n * peelConst C κ B * (W * (η * δ + ε)))) := by
              refine mul_le_mul_of_nonneg_left ?_ hφ0
              refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h2).trans ?_)
              rw [nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (hcard _) (by positivity)
          _ = n * peelConst C κ B * (φ * (Fintype.card V * W) * (η * δ + ε)) := by ring
          _ = _ := by rw [hφW]
      calc _ ≤ _ := add_le_add h1 hfirst
        _ = _ := by ring
    intro S Y x a b K hK hB hS hx ha hb hxa hxb hκ
    push_cast at hκ ⊢
    by_cases h : ∃ i, i ≠ 0 ∧ i ∈ K
    · exact key S Y x a b K h hB hS hx ha hb hxa hxb hκ
    · have h0 : 0 ∈ K := by
        obtain ⟨i, hi⟩ := hK
        by_contra h0
        exact h ⟨i, fun h1 => h0 (h1 ▸ hi), hi⟩
      have h1 := key S Y x b a (K.image Fin.rev) ⟨Fin.last _, by simp [Fin.ext_iff], by
        rw [mem_image]; exact ⟨0, h0, Fin.rev_zero _⟩⟩ hB hS hx hb ha hxb hxa hκ
      rw [← sumInj_rev] at h1
      simpa only [word_rev] using h1

end Calculus

end Hyp

/-! ### Clean steps -/

section Clean

variable [Fintype V] {m : ℕ}

/-- The link pair at position `k` occurs only once in the sequence. -/
def Single (c : Links V m) (k : Fin m) : Prop := ∀ j, link c j = link c k → j = k

open Classical in
/-- The clean steps: those between two link pairs that each occur only once. -/
noncomputable def cleanSteps (c : Links V m) : Finset (Fin (m + 1)) :=
  univ.filter fun i => ∃ k l : Fin m, i = k.succ ∧ i = l.castSucc ∧ Single c k ∧ Single c l

lemma mem_cleanSteps {c : Links V m} {i : Fin (m + 1)} : i ∈ cleanSteps c ↔
    ∃ k l : Fin m, i = k.succ ∧ i = l.castSucc ∧ Single c k ∧ Single c l := by simp [cleanSteps]

/-- **There are at least `ℓ - 2 - 4 ϰ` clean steps,** where `ϰ = m - r` counts the repeated links. -/
lemma card_cleanSteps (c : Links V m) :
    m ≤ (cleanSteps c).card + 1 + 4 * (m - numLinks c) := by
  classical
  set Z := univ.filter fun k => ¬Single c k with hZ
  have h1 : 2 * (Z.image (link c)).card ≤ Z.card := by
    refine mul_card_image_le_card Z 2 fun e he => ?_
    obtain ⟨k, hk, rfl⟩ := mem_image.1 he
    have hk' := (mem_filter.1 hk).2
    simp only [Single, not_forall] at hk'
    obtain ⟨j, hj, hjk⟩ := hk'
    refine one_lt_card.2 ⟨k, mem_filter.2 ⟨hk, rfl⟩, j, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,
      fun h => hjk (h k hj.symm).symm⟩, hj⟩, fun h => hjk h.symm⟩
  have h2 : numLinks c ≤ (univ.filter fun k => Single c k).card + (Z.image (link c)).card := by
    have h3 : univ.image (link c) ⊆ (univ.filter fun k => Single c k).image (link c) ∪
        Z.image (link c) := by
      intro e he
      obtain ⟨k, -, rfl⟩ := mem_image.1 he
      by_cases hk : Single c k
      · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hk⟩))
      · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hk⟩))
    exact (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  have h4 : (univ.filter fun k => Single c k).card + Z.card = m := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun k => Single c k)
    rw [card_univ, Fintype.card_fin] at this
    exact this
  have h5 : (cleanSteps c)ᶜ ⊆ {0, Fin.last m} ∪ (Z.image Fin.succ ∪ Z.image Fin.castSucc) := by
    intro i hi
    rw [mem_compl, mem_cleanSteps] at hi
    simp only [mem_union, mem_insert, mem_singleton, mem_image]
    by_cases h0 : i = 0
    · exact Or.inl (Or.inl h0)
    by_cases hl : i = Fin.last m
    · exact Or.inl (Or.inr hl)
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 h0
    obtain ⟨l, hl'⟩ := Fin.exists_castSucc_eq.2 hl
    by_cases hk : Single c k
    · by_cases hs : Single c l
      · exact absurd ⟨k, l, rfl, hl'.symm, hk, hs⟩ hi
      · exact Or.inr (Or.inr ⟨l, mem_filter.2 ⟨mem_univ _, hs⟩, hl'⟩)
    · exact Or.inr (Or.inl ⟨k, mem_filter.2 ⟨mem_univ _, hk⟩, rfl⟩)
  have h6 : ((cleanSteps c)ᶜ).card ≤ 2 + (Z.card + Z.card) :=
    (card_le_card h5).trans ((card_union_le _ _).trans (Nat.add_le_add card_le_two
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))))
  have h7 := card_add_card_compl (cleanSteps c)
  rw [Fintype.card_fin] at h7
  have h8 := numLinks_le c
  omega

section Location

variable {X : Finset V} {x a b : V} {c : Links V m} (hP : IsPacking (univ.image (linkBlock x c)))
  (hX : Fresh X c) (ha : a ∈ X) (hb : b ∈ X)

include hP hX ha hb

/-- The second point of a link that occurs once lies only on the step that leaves the link. -/
lemma snd_mem_step {k : Fin m} (hk : Single c k) {j : Fin (m + 1)} (h : (c k).2 ∈ step a b c j) :
    j = k.succ := by
  have hsh : ∀ i, (c k).2 ∈ link c i → i = k := fun i hi =>
    hk i (link_eq_of_share hP hi (Sym2.mem_mk_right _ _))
  rcases Sym2.mem_iff.1 h with h | h
  · rcases stepL_cases a c j with ⟨-, h1⟩ | ⟨i, hi, h1⟩
    · exact absurd (by rw [h, h1]; exact ha) (hX k).2
    · rw [hi, hsh i (by rw [h, h1]; exact Sym2.mem_mk_right _ _)]
  · rcases stepR_cases b c j with ⟨-, h1⟩ | ⟨i, -, h1⟩
    · exact absurd (by rw [h, h1]; exact hb) (hX k).2
    · have h2 := hsh i (by rw [h, h1]; exact Sym2.mem_mk_left _ _)
      obtain ⟨-, -, h3⟩ := ne_of_card_triple (hP.1 _ (mem_image_of_mem _ (mem_univ k)))
      exact absurd (by rw [h, h1, h2]) h3.symm

/-- The first point of a link that occurs once lies only on the step that enters the link. -/
lemma fst_mem_step' {k : Fin m} (hk : Single c k) {j : Fin (m + 1)} (h : (c k).1 ∈ step a b c j) :
    j = k.castSucc := by
  have hsh : ∀ i, (c k).1 ∈ link c i → i = k := fun i hi =>
    hk i (link_eq_of_share hP hi (Sym2.mem_mk_left _ _))
  rcases Sym2.mem_iff.1 h with h | h
  · rcases stepL_cases a c j with ⟨-, h1⟩ | ⟨i, -, h1⟩
    · exact absurd (by rw [h, h1]; exact ha) (hX k).1
    · have h2 := hsh i (by rw [h, h1]; exact Sym2.mem_mk_right _ _)
      obtain ⟨-, -, h3⟩ := ne_of_card_triple (hP.1 _ (mem_image_of_mem _ (mem_univ k)))
      exact absurd (by rw [h, h1, h2]) h3
  · rcases stepR_cases b c j with ⟨-, h1⟩ | ⟨i, hi, h1⟩
    · exact absurd (by rw [h, h1]; exact hb) (hX k).1
    · rw [hi, hsh i (by rw [h, h1]; exact Sym2.mem_mk_left _ _)]

/-- An end point of a clean step is fresh and lies on no other step. -/
lemma mem_cleanStep {i : Fin (m + 1)} (hi : i ∈ cleanSteps c) {v : V} (hv : v ∈ step a b c i) :
    v ∉ X ∧ (∀ j, v ∈ step a b c j → j = i) ∧ ∃ k, Single c k ∧ v ∈ link c k := by
  obtain ⟨k, l, hk, hl, h1, h2⟩ := mem_cleanSteps.1 hi
  have h3 : step a b c i = s((c k).2, (c l).1) := by
    rw [step]
    congr 1
    · rw [hk, stepL_succ]
    · rw [hl, stepR_castSucc]
  rw [h3] at hv
  rcases Sym2.mem_iff.1 hv with rfl | rfl
  · exact ⟨(hX k).2, fun j hj => (snd_mem_step hP hX ha hb h1 hj).trans hk.symm, k, h1,
      Sym2.mem_mk_right _ _⟩
  · exact ⟨(hX l).1, fun j hj => (fst_mem_step' hP hX ha hb h2 hj).trans hl.symm, l, h2,
      Sym2.mem_mk_left _ _⟩

end Location

/-- `T` with the additional free pairs `R`. -/
def Prescription.addFree (T : Prescription V) (R : Finset (Sym2 V)) : Prescription V :=
  ⟨T.blocks, T.free ∪ R⟩

/-- The pairs in `E` are disjoint, not in `F`, not covered by blocks of `T`, and their points lie on no
free pair of `T`. -/
structure Detached (F : SimpleGraph V) (T : Prescription V) (E : Finset (Sym2 V)) : Prop where
  proper : ∀ e ∈ E, ¬e.IsDiag
  avoids : ∀ u v, s(u, v) ∈ E → ¬F.Adj u v
  notMem : ∀ e ∈ E, e ∉ T.blockPairs
  isolated : ∀ e ∈ E, ∀ v ∈ e, ∀ e' ∈ T.free, v ∉ e'
  pairwise : ∀ e ∈ E, ∀ e' ∈ E, ∀ v, v ∈ e → v ∈ e' → e = e'

/-- Detached pairs do not influence compatibility. -/
lemma Detached.compatible {F : SimpleGraph V} {T : Prescription V} {E R : Finset (Sym2 V)}
    (h : Detached F T E) (hT : Compatible F T) (hR : R ⊆ E) : Compatible F (T.addFree R) where
  packing := hT.packing
  proper e he := (mem_union.1 he).elim (hT.proper e) fun he => h.proper e (hR he)
  disjoint := by
    rw [Finset.disjoint_left]
    intro e he he'
    rcases mem_union.1 he with he | he
    · exact Finset.disjoint_left.1 hT.disjoint he he'
    · exact h.notMem e (hR he) he'
  avoids u v huv := by
    rcases mem_pairs.1 huv with he | he
    · rcases mem_union.1 he with he | he
      · exact hT.avoids u v (mem_pairs.2 (Or.inl he))
      · exact h.avoids u v (hR he)
    · exact hT.avoids u v (mem_pairs.2 (Or.inr he))

/-- **The structure of the main term at clean steps.** The function `f` is supported on compatible
prescriptions, and adding a set `R` of detached free pairs to `T` multiplies it by a product over `R`,
whose factors are `h (1 + O(θ)) / N`, and by a bounded polynomial of degree at most three in the
indicators of the pairs. For `M` the polynomial is constant (`cleanFactor_mainTerm`); for `M̂` it is
`1 + Ψ / N` (`Pinning/Marginals`). -/
structure CleanFactor (F : SimpleGraph V) (h : ℝ) (f : Prescription V → ℝ) (B : ℕ) (C θ : ℝ) :
    Prop where
  zero : ∀ S, ¬Compatible F S → f S = 0
  factor : ∀ T E, Compatible F T → Detached F T E → T.size + E.card ≤ B →
    ∃ (u : Sym2 V → ℝ) (q : Finset (Sym2 V) → ℝ), q ∈ Poly (Sym2 V) 3 ∧
      (∀ e ∈ E, |u e - (Fintype.card V : ℝ)⁻¹| ≤ C * θ * (Fintype.card V : ℝ)⁻¹) ∧
      (∀ R ⊆ E, |q R| ≤ C) ∧
      ∀ R ⊆ E, f (T.addFree R) = weight h T * (h ^ R.card * ∏ e ∈ R, u e) * q R

lemma CleanFactor.dominated {F : SimpleGraph V} {h : ℝ} {f : Prescription V → ℝ} {B : ℕ} {C θ : ℝ}
    (hf : CleanFactor F h f B C θ) (hh : 0 ≤ h) : Dominated F h B f C where
  zero := hf.zero
  bound S hS := by
    have hw := weight_nonneg hh S
    by_cases hc : Compatible F S
    · obtain ⟨u, q, -, -, h1, h2⟩ := hf.factor S ∅ hc ⟨by simp, by simp, by simp, by simp, by simp⟩
        (by simpa using hS)
      have h3 := h2 ∅ (by simp)
      have h4 : S.addFree ∅ = S := by ext <;> simp [Prescription.addFree]
      rw [h4] at h3
      rw [h3, card_empty, pow_zero, prod_empty, mul_one, mul_one, abs_mul, abs_of_nonneg hw, mul_comm]
      exact mul_le_mul_of_nonneg_right (h1 ∅ (by simp)) hw
    · rw [hf.zero S hc, abs_zero]
      by_cases hC : 0 ≤ C
      · positivity
      · exfalso
        obtain ⟨u, q, -, -, h1, -⟩ := hf.factor ∅ ∅ (compatible_empty F)
          ⟨by simp, by simp, by simp, by simp, by simp⟩ (by simp)
        exact hC ((abs_nonneg _).trans (h1 ∅ (by simp)))

lemma sum_split {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι) (g : Finset ι → ℝ) :
    ∑ K, g K = ∑ K₀ ∈ Jᶜ.powerset, ∑ R ∈ J.powerset, g (K₀ ∪ (J \ R)) := by
  rw [← sum_product']
  refine sum_nbij' (fun K => (K \ J, J \ K)) (fun p => p.1 ∪ (J \ p.2)) ?_ ?_ ?_ ?_ ?_
  · intro K _
    refine mem_product.2 ⟨mem_powerset.2 fun i hi => mem_compl.2 (mem_sdiff.1 hi).2,
      mem_powerset.2 sdiff_subset⟩
  · intro p _; exact mem_univ _
  · intro K _
    ext i
    simp only [mem_union, mem_sdiff]
    tauto
  · rintro ⟨K, R⟩ h
    obtain ⟨h1, h2⟩ := mem_product.1 h
    have h1' : ∀ i ∈ K, i ∉ J := fun i hi => mem_compl.1 (mem_powerset.1 h1 hi)
    have h2' : ∀ i ∈ R, i ∈ J := fun i hi => mem_powerset.1 h2 hi
    refine Prod.ext ?_ ?_ <;>
    · ext i
      have := h1' i
      have := h2' i
      simp only [mem_union, mem_sdiff]
      tauto
  · intro K _
    congr 1
    ext i
    simp only [mem_union, mem_sdiff]
    tauto

/-- **The gain at the clean steps of one sequence.** -/
theorem centred_clean_le {F : SimpleGraph V} {h : ℝ} {f : Prescription V → ℝ} {B : ℕ} {C θ : ℝ}
    (hf : CleanFactor F h f B C θ) (hC : 1 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh : 1 ≤ h)
    (hhN : h ≤ Fintype.card V) {S : Prescription V} {X : Finset V} {x a b : V} {c : Links V m}
    (hm : 0 < m) (hB : S.size + 2 * m + 1 ≤ B) (hS : S.Within X) (hX : Fresh X c) (hx : x ∈ X)
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (hP : IsPacking (univ.image (linkBlock x c)))
    (hF : ∀ i ∈ cleanSteps c, ∀ u v, step a b c i = s(u, v) → ¬F.Adj u v) :
    |(Fintype.card V : ℝ) * centred h f S x a b c| ≤ 2 ^ (m + 1) * (C * (6 * C) ^ (m + 1)) *
      (weight h S * (((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) * (h⁻¹) ^ (m - numLinks c))) *
        θ ^ ((cleanSteps c).card - 3) := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by linarith
  have hh0 : 0 < h := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hw := weight_nonneg hh0.le S
  set J := cleanSteps c with hJ
  set st := step a b c with hst
  have hinj : ∀ i ∈ J, ∀ j, st i = st j → j = i := by
    intro i hi j hij
    refine (mem_cleanStep hP hX ha hb hi (v := stepL a c i) (Sym2.mem_mk_left _ _)).2.1 j ?_
    rw [← hst, ← hij]; exact Sym2.mem_mk_left _ _
  have hcardJ : (J.image st).card = J.card :=
    card_image_of_injOn fun i hi j _ hij => (hinj i hi j hij).symm
  set W : ℝ := weight h S * (((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) * (h⁻¹) ^ (m - numLinks c))
    with hW
  have hW0 : 0 ≤ W := by positivity
  -- the sum over the choices at the clean steps
  have key : ∀ K₀ ∈ Jᶜ.powerset, |∑ R ∈ J.powerset, (Fintype.card V : ℝ) *
      ((-1) ^ (K₀ ∪ (J \ R)).card * word h f S x a b c (K₀ ∪ (J \ R)))| ≤
      C * (6 * C) ^ (m + 1) * W * θ ^ (J.card - 3) := by
    intro K₀ hK₀
    have hK₀' : ∀ i ∈ K₀, i ∉ J := fun i hi => mem_compl.1 (mem_powerset.1 hK₀ hi)
    set T₀ := S ∪ chain x a b c (K₀ ∪ J) with hT₀
    have hT : ∀ R ⊆ J, S ∪ chain x a b c (K₀ ∪ (J \ R)) = T₀.addFree (R.image st) := by
      intro R hR
      ext z
      · rfl
      · simp only [hT₀, chain, Prescription.addFree, free_union, mem_union, mem_image, mem_compl,
          mem_sdiff, not_or, not_and, not_not]
        constructor
        · rintro (h1 | ⟨i, ⟨h1, h2⟩, h3⟩)
          · exact Or.inl (Or.inl h1)
          · by_cases hi : i ∈ J
            · exact Or.inr ⟨i, h2 hi, h3⟩
            · exact Or.inl (Or.inr ⟨i, ⟨h1, hi⟩, h3⟩)
        · rintro ((h1 | ⟨i, ⟨h1, h2⟩, h3⟩) | ⟨i, h1, h3⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨i, ⟨h1, fun h4 => absurd h4 h2⟩, h3⟩
          · exact Or.inr ⟨i, ⟨fun h4 => hK₀' i h4 (hR h1), fun _ => h1⟩, h3⟩
    by_cases hc : Compatible F T₀
    swap
    · rw [sum_eq_zero, abs_zero]
      · positivity
      · intro R hR
        rw [word, hf.zero, mul_zero, mul_zero, mul_zero]
        rw [hT R (mem_powerset.1 hR)]
        exact fun h1 => hc (h1.mono (Subset.refl _) subset_union_left)
    -- the clean steps are detached
    have hdet : Detached F T₀ (J.image st) := by
      have hends : ∀ e ∈ J.image st, ∀ v ∈ e, ∃ i ∈ J, st i = e ∧ v ∉ X ∧
          (∀ j, v ∈ st j → j = i) ∧ ∃ k, Single c k ∧ v ∈ link c k := by
        intro e he v hv
        obtain ⟨i, hi, rfl⟩ := mem_image.1 he
        exact ⟨i, hi, rfl, mem_cleanStep hP hX ha hb hi hv⟩
      -- the two points of a clean step are in different links
      have hdiff : ∀ i ∈ J, ∀ j, ¬(stepL a c i ∈ link c j ∧ stepR b c i ∈ link c j) := by
        rintro i hi j ⟨h1, h2⟩
        obtain ⟨k, l, hk, hl, h3, h4⟩ := mem_cleanSteps.1 hi
        have h5 : j = k := h3 j (link_eq_of_share hP h1
          (by rw [hk, stepL_succ]; exact Sym2.mem_mk_right _ _))
        have h6 : j = l := h4 j (link_eq_of_share hP h2
          (by rw [hl, stepR_castSucc]; exact Sym2.mem_mk_left _ _))
        rw [hk, ← h5, h6] at hl
        exact absurd (congrArg Fin.val hl) (by simp)
      have hmemlink : ∀ i ∈ J, (∃ j, stepL a c i ∈ link c j) := by
        intro i hi
        obtain ⟨k, l, hk, hl, h3, h4⟩ := mem_cleanSteps.1 hi
        exact ⟨k, by rw [hk, stepL_succ]; exact Sym2.mem_mk_right _ _⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        obtain ⟨i, hi, rfl⟩ := mem_image.1 he
        rw [hst, step, Sym2.mk_isDiag_iff]
        intro h1
        obtain ⟨j, hj⟩ := hmemlink i hi
        exact hdiff i hi j ⟨hj, h1 ▸ hj⟩
      · intro u v huv
        obtain ⟨i, hi, h1⟩ := mem_image.1 huv
        exact hF i hi u v h1
      · intro e he h1
        obtain ⟨i, hi, rfl⟩ := mem_image.1 he
        rw [hst, step] at h1
        obtain ⟨-, D, hD, h2, h3⟩ := mem_blockPairs.1 h1
        have hL := mem_cleanStep hP hX ha hb hi (v := stepL a c i) (Sym2.mem_mk_left _ _)
        have hR := mem_cleanStep hP hX ha hb hi (v := stepR b c i) (Sym2.mem_mk_right _ _)
        rcases mem_union.1 hD with hD | hD
        · exact hL.1 (hS.1 D hD _ h2)
        · obtain ⟨j, -, rfl⟩ := mem_image.1 hD
          have h4 : ∀ v, v ∉ X → v ∈ linkBlock x c j → v ∈ link c j := by
            intro v hv hv'
            simp only [linkBlock, mem_insert, mem_singleton] at hv'
            rcases hv' with rfl | hv'
            · exact absurd hx hv
            · exact Sym2.mem_iff.2 hv'
          exact hdiff i hi j ⟨h4 _ hL.1 h2, h4 _ hR.1 h3⟩
      · intro e he v hv e' he' hv'
        obtain ⟨i, hi, -, h1, h2, -⟩ := hends e he v hv
        rcases mem_union.1 he' with he' | he'
        · exact h1 (hS.2 e' he' v hv')
        · obtain ⟨j, hj, rfl⟩ := mem_image.1 he'
          rw [h2 j hv'] at hj
          exact mem_compl.1 hj (mem_union_right _ hi)
      · intro e he e' he' v hv hv'
        obtain ⟨i, hi, h3, h1, h2, -⟩ := hends e he v hv
        obtain ⟨j, hj, h4, -⟩ := hends e' he' v hv'
        rw [← h3, ← h4, h2 j (h4 ▸ hv')]
    have hKJ : (K₀ ∪ J).card = K₀.card + J.card :=
      card_union_of_disjoint (Finset.disjoint_left.2 hK₀')
    have hKJ' : K₀.card + J.card ≤ m + 1 := by
      rw [← hKJ]; simpa using card_le_univ (K₀ ∪ J)
    have hsize : T₀.size + (J.image st).card ≤ B := by
      have h1 := size_union_le S (chain x a b c (K₀ ∪ J))
      have h2 : (chain x a b c (K₀ ∪ J)).blocks.card ≤ m := card_image_le.trans (by simp)
      have h3 : (chain x a b c (K₀ ∪ J)).free.card ≤ m + 1 - (K₀.card + J.card) := by
        refine card_image_le.trans ?_
        rw [card_compl, hKJ, Fintype.card_fin]
      have h1' : (chain x a b c (K₀ ∪ J)).size = (chain x a b c (K₀ ∪ J)).blocks.card +
        (chain x a b c (K₀ ∪ J)).free.card := rfl
      rw [hcardJ, hT₀]
      omega
    obtain ⟨u, q, hq, hu, hqC, hfac⟩ := hf.factor T₀ (J.image st) hc hdet hsize
    -- rewrite the sum as a sum over the choices
    set pref : ℝ := (-1) ^ K₀.card * ((Fintype.card V : ℝ) * (((Fintype.card V : ℝ)⁻¹) ^ K₀.card *
      (h⁻¹) ^ (m + 1 - (K₀.card + J.card)))) * weight h T₀ with hpref
    have hterm : ∀ R ∈ J.powerset, (Fintype.card V : ℝ) *
        ((-1) ^ (K₀ ∪ (J \ R)).card * word h f S x a b c (K₀ ∪ (J \ R))) =
        pref * ((∏ e ∈ R.image st, u e) * (-(Fintype.card V : ℝ)⁻¹) ^ (J.image st \ R.image st).card *
          q (R.image st)) := by
      intro R hR
      have hRJ := mem_powerset.1 hR
      have h1 : (K₀ ∪ (J \ R)).card = K₀.card + (J \ R).card :=
        card_union_of_disjoint (Finset.disjoint_left.2 fun i hi h2 => hK₀' i hi (mem_sdiff.1 h2).1)
      have h2 : (R.image st).card = R.card :=
        card_image_of_injOn fun i hi j _ hij => (hinj i (hRJ hi) j hij).symm
      have h3 : (J.image st \ R.image st).card = (J \ R).card := by
        rw [card_sdiff_of_subset (image_subset_image hRJ), hcardJ, h2, card_sdiff_of_subset hRJ]
      have h4 := card_sdiff_add_card_eq_card hRJ
      have h5 : m + 1 - (K₀.card + (J \ R).card) = (m + 1 - (K₀.card + J.card)) + R.card := by omega
      have h6 : (h⁻¹) ^ R.card * h ^ R.card = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hh0.ne', one_pow]
      rw [word, hT R hRJ, hfac _ (image_subset_image hRJ), h1, h2, h3, h5, pow_add, pow_add, pow_add,
        hpref, neg_pow ((Fintype.card V : ℝ)⁻¹)]
      linear_combination ((Fintype.card V : ℝ) * (-1) ^ K₀.card * (-1) ^ (J \ R).card *
        ((Fintype.card V : ℝ)⁻¹) ^ K₀.card * ((Fintype.card V : ℝ)⁻¹) ^ (J \ R).card *
        (h⁻¹) ^ (m + 1 - (K₀.card + J.card)) * weight h T₀ * (∏ e ∈ R.image st, u e) *
        q (R.image st)) * h6
    have hsum : ∑ R ∈ J.powerset, (Fintype.card V : ℝ) *
        ((-1) ^ (K₀ ∪ (J \ R)).card * word h f S x a b c (K₀ ∪ (J \ R))) =
        pref * choiceSum u (Fintype.card V : ℝ)⁻¹ (J.image st) q := by
      rw [sum_congr rfl hterm, ← mul_sum, choiceSum, powerset_image, sum_image]
      intro R hR R' hR' hRR
      have h7 : ∀ R₁ R₂ : Finset (Fin (m + 1)), R₁ ⊆ J → R₁.image st = R₂.image st → R₁ ⊆ R₂ := by
        intro R₁ R₂ h8 h9 i hi
        have h10 : st i ∈ R₂.image st := h9 ▸ mem_image_of_mem _ hi
        obtain ⟨j, hj, hij⟩ := mem_image.1 h10
        rwa [← hinj i (h8 hi) j hij.symm]
      exact Subset.antisymm (h7 R R' (mem_powerset.1 hR) hRR)
        (h7 R' R (mem_powerset.1 hR') hRR.symm)
    have hNi : 0 ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.2 hN.le
    have hgain := abs_choiceSum_le (c := 2 * C) hNi hθ0 hθ1 (by positivity) (J.image st) 3 q C hq hqC
      (fun e he => by
        have h1 := hu e he
        have h2 : C * θ * (Fintype.card V : ℝ)⁻¹ ≤ C * (Fintype.card V : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ hNi
          exact mul_le_of_le_one_right hC0 hθ1
        have h3 : (Fintype.card V : ℝ)⁻¹ ≤ C * (Fintype.card V : ℝ)⁻¹ :=
          le_mul_of_one_le_left hNi hC
        have h4 := abs_sub_abs_le_abs_sub (u e) (Fintype.card V : ℝ)⁻¹
        rw [abs_of_nonneg hNi] at h4
        linarith)
      (fun e he => (hu e he).trans (by
        have : 0 ≤ C * θ * (Fintype.card V : ℝ)⁻¹ := by positivity
        linarith))
    rw [hcardJ] at hgain
    rw [hsum, abs_mul]
    have hprefabs : |pref| * ((Fintype.card V : ℝ)⁻¹) ^ J.card ≤ W := by
      have h1 := word_weight_le hh hhN hm hS hX ha hb hab hP (K₀ ∪ J)
      rw [hKJ, pow_add] at h1
      rw [hpref, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (weight_nonneg hh0.le _), abs_of_nonneg (by positivity)]
      calc _ = _ := by ring
        _ ≤ _ := h1
    have h6C : (1 : ℝ) ≤ 6 * C := by linarith
    calc |pref| * |choiceSum u (Fintype.card V : ℝ)⁻¹ (J.image st) q|
        ≤ |pref| * (C * (3 * (2 * C) * (Fintype.card V : ℝ)⁻¹) ^ J.card * θ ^ (J.card - 3)) :=
          mul_le_mul_of_nonneg_left hgain (abs_nonneg _)
      _ = C * (6 * C) ^ J.card * (|pref| * ((Fintype.card V : ℝ)⁻¹) ^ J.card) *
            θ ^ (J.card - 3) := by rw [mul_pow (3 * (2 * C))]; ring
      _ ≤ C * (6 * C) ^ (m + 1) * W * θ ^ (J.card - 3) := by
          have h7 : J.card ≤ m + 1 := by omega
          gcongr
  rw [centred, sum_split J, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ K₀ ∈ Jᶜ.powerset, |(Fintype.card V : ℝ) * ∑ R ∈ J.powerset,
      (-1) ^ (K₀ ∪ (J \ R)).card * word h f S x a b c (K₀ ∪ (J \ R))| ≤
      C * (6 * C) ^ (m + 1) * W * θ ^ (J.card - 3) := fun K₀ hK₀ => by
    rw [mul_sum]; exact key K₀ hK₀
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul, card_powerset]
  have h2 : ((2 ^ (Jᶜ).card : ℕ) : ℝ) ≤ 2 ^ (m + 1) := by
    push_cast
    refine pow_le_pow_right₀ (by norm_num) ?_
    simpa using card_le_univ Jᶜ
  calc _ ≤ 2 ^ (m + 1) * (C * (6 * C) ^ (m + 1) * W * θ ^ (J.card - 3)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

/-! #### Clean steps on forbidden pairs are rare -/

/-- One of the two points of a pair. -/
def sel (s : Bool) (p : V × V) : V := bif s then p.2 else p.1

lemma card_forb_le {F : SimpleGraph V} {Δ : ℕ} (hΔ : ∀ v, forbDeg F v ≤ Δ) {r : ℕ} {s t : Fin r}
    (hst : s ≠ t) (α β : Bool) [DecidablePred fun f : Fin r → V × V =>
      F.Adj (sel α (f s)) (sel β (f t))] :
    (univ.filter fun f : Fin r → V × V => F.Adj (sel α (f s)) (sel β (f t))).card ≤
      Δ * Fintype.card V ^ (2 * r - 1) := by
  classical
  let Θ : (Fin r → V × V) → ({i // i ≠ t} → V × V) × V := fun f => (fun i => f i, sel (!β) (f t))
  have h1 := card_le_mul_card_image (f := Θ)
    (univ.filter fun f : Fin r → V × V => F.Adj (sel α (f s)) (sel β (f t))) Δ ?_
  · refine h1.trans (Nat.mul_le_mul_left _ ((card_le_univ _).trans (le_of_eq ?_)))
    have h2 : Fintype.card {i : Fin r // i ≠ t} = r - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, h2, ← sq, ← pow_mul, ← pow_succ]
    congr 1
    have := s.isLt
    omega
  · rintro ⟨g, w⟩ -
    refine (card_le_card_of_injOn (fun f => sel β (f t))
      (t := univ.filter fun v => F.Adj (sel α (g ⟨s, hst⟩)) v) ?_ ?_).trans (hΔ _)
    · intro f hf
      obtain ⟨h2, h3⟩ := mem_filter.1 hf
      have h4 : g ⟨s, hst⟩ = f s := (congrFun (congrArg Prod.fst h3) ⟨s, hst⟩).symm
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, h4]
      exact (mem_filter.1 h2).2
    · intro f hf f' hf' hff
      obtain ⟨-, h3⟩ := mem_filter.1 hf
      obtain ⟨-, h3'⟩ := mem_filter.1 hf'
      have h4 := h3.trans h3'.symm
      funext i
      by_cases hi : i = t
      · subst hi
        have h5 : sel (!β) (f i) = sel (!β) (f' i) := congrArg Prod.snd h4
        have h6 : sel β (f i) = sel β (f' i) := hff
        cases β
        · exact Prod.ext h6 h5
        · exact Prod.ext h5 h6
      · exact congrFun (congrArg Prod.fst h4) ⟨i, hi⟩

/-- A sequence with `r` different links is given by `r` pairs and a pattern. -/
lemma exists_pattern {r : ℕ} {c : Links V m} (hr : numLinks c = r) :
    ∃ (f : Fin r → V × V) (σ : Fin m → Fin r × Bool), ∀ i,
      c i = bif (σ i).2 then (f (σ i).1).swap else f (σ i).1 := by
  classical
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
  refine ⟨f, fun i => (k i, decide (c i ≠ f (k i))), fun i => ?_⟩
  by_cases h2 : c i = f (k i)
  · simp [← h2]
  · simp only [ne_eq, h2, not_false_iff, decide_true, Bool.cond_true]
    exact (hf i).resolve_left h2

open Classical in
/-- The sequences in which some clean step is a pair of `F`. -/
noncomputable def forbSeqs (F : SimpleGraph V) (m : ℕ) : Finset (Links V m) :=
  univ.filter fun c => ∃ k l : Fin m, k.succ = l.castSucc ∧ Single c k ∧ F.Adj (c k).2 (c l).1

lemma card_forbSeqs_le {F : SimpleGraph V} {Δ : ℕ} (hΔ : ∀ v, forbDeg F v ≤ Δ) (r : ℕ) :
    ((forbSeqs F m).filter fun c => numLinks c = r).card ≤
      (2 * r) ^ m * (m * m) * (Δ * Fintype.card V ^ (2 * r - 1)) := by
  classical
  let Φ : (Fin m → Fin r × Bool) → (Fin r → V × V) → Links V m := fun σ f i =>
    bif (σ i).2 then (f (σ i).1).swap else f (σ i).1
  let G : ((Fin m → Fin r × Bool) × (Fin m × Fin m)) → Finset (Links V m) := fun p =>
    if (p.1 p.2.1).1 ≠ (p.1 p.2.2).1 then
      (univ.filter fun f : Fin r → V × V => F.Adj (sel (!(p.1 p.2.1).2) (f (p.1 p.2.1).1))
        (sel (p.1 p.2.2).2 (f (p.1 p.2.2).1))).image (Φ p.1) else ∅
  have h1 : (forbSeqs F m).filter (fun c => numLinks c = r) ⊆ univ.biUnion G := by
    intro c hc
    obtain ⟨h2, h3⟩ := mem_filter.1 hc
    obtain ⟨k, l, hkl, hk, hadj⟩ := (mem_filter.1 h2).2
    obtain ⟨f, σ, hf⟩ := exists_pattern h3
    have hne : (σ k).1 ≠ (σ l).1 := by
      intro h4
      have h5 : link c l = link c k := by
        have h6 : ∀ i, link c i = s((f (σ i).1).1, (f (σ i).1).2) := by
          intro i
          rw [link, hf i]
          cases (σ i).2
          · rfl
          · exact Sym2.eq_swap
        rw [h6, h6, h4]
      have h7 := hk l h5
      rw [h7] at hkl
      exact absurd (congrArg Fin.val hkl) (by simp)
    refine mem_biUnion.2 ⟨(σ, (k, l)), mem_univ _, ?_⟩
    simp only [G, hne, ne_eq, not_false_iff, ite_true]
    refine mem_image.2 ⟨f, mem_filter.2 ⟨mem_univ _, ?_⟩, funext fun i => (hf i).symm⟩
    have h8 : (c k).2 = sel (!(σ k).2) (f (σ k).1) := by
      rw [hf k]; cases (σ k).2 <;> rfl
    have h9 : (c l).1 = sel (σ l).2 (f (σ l).1) := by
      rw [hf l]; cases (σ l).2 <;> rfl
    rwa [← h8, ← h9]
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ (Δ * Fintype.card V ^ (2 * r - 1))
    fun p _ => ?_).trans (le_of_eq ?_))
  · by_cases hne : (p.1 p.2.1).1 ≠ (p.1 p.2.2).1
    · simp only [G, hne, ne_eq, not_false_iff, ite_true]
      exact card_image_le.trans (card_forb_le hΔ hne _ _)
    · simp only [G, hne, ite_false, card_empty]
      exact Nat.zero_le _
  · simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [mul_comm r 2]

/-- The normalized number of sequences with a clean step in `F` is `O(Δ / N)`. -/
lemma sum_forbSeqs_le {F : SimpleGraph V} {Δ : ℕ} (hΔ : ∀ v, forbDeg F v ≤ Δ)
    (hN : (1 : ℝ) ≤ Fintype.card V) :
    ∑ c ∈ forbSeqs F m, ((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) ≤
      (m + 1) * ((2 * m) ^ m * (m * m)) * (Δ * (Fintype.card V : ℝ)⁻¹) := by
  have hN0 : (0 : ℝ) < Fintype.card V := by linarith
  rw [← sum_fiberwise_of_maps_to (t := range (m + 1)) (g := numLinks)
    fun c _ => mem_range.2 (Nat.lt_succ_of_le (numLinks_le c))]
  have h2 : ∀ r ∈ range (m + 1), ∑ c ∈ (forbSeqs F m).filter (fun c => numLinks c = r),
      ((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) ≤
      ((2 * m) ^ m * (m * m)) * (Δ * (Fintype.card V : ℝ)⁻¹) := by
    intro r hr
    have h3 : ∀ c ∈ (forbSeqs F m).filter (fun c => numLinks c = r),
        ((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) = ((Fintype.card V : ℝ)⁻¹) ^ (2 * r) :=
      fun c hc => by rw [(mem_filter.1 hc).2]
    rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have h4 : (forbSeqs F m).filter (fun c => numLinks c = 0) = ∅ := by
        classical
        refine filter_eq_empty_iff.2 fun c hc h5 => ?_
        obtain ⟨k, -⟩ := (mem_filter.1 hc).2
        have h6 : link c k ∈ univ.image (link c) := mem_image_of_mem _ (mem_univ k)
        rw [numLinks, card_eq_zero] at h5
        rw [h5] at h6
        exact absurd h6 (notMem_empty _)
      rw [h4]; simp only [card_empty, Nat.cast_zero, zero_mul]; positivity
    have h4 : (((forbSeqs F m).filter fun c => numLinks c = r).card : ℝ) ≤
        (2 * m) ^ m * (m * m) * (Δ * (Fintype.card V : ℝ) ^ (2 * r - 1)) := by
      have h5 : (((forbSeqs F m).filter fun c => numLinks c = r).card : ℝ) ≤
          (2 * r) ^ m * (m * m) * (Δ * (Fintype.card V : ℝ) ^ (2 * r - 1)) := by
        exact_mod_cast card_forbSeqs_le (m := m) hΔ r
      refine h5.trans ?_
      have h6 : (r : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hr)
      gcongr
    calc _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (2 * m) ^ m * (m * m) * (Δ * (((Fintype.card V : ℝ) * (Fintype.card V : ℝ)⁻¹) ^
            (2 * r - 1) * (Fintype.card V : ℝ)⁻¹)) := by
          conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, pow_succ]
          rw [Nat.add_sub_cancel, mul_pow]; ring
      _ = _ := by rw [mul_inv_cancel₀ hN0.ne', one_pow, one_mul]
  refine (sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
  rw [card_range, nsmul_eq_mul]; push_cast; ring

/-- The constant of `centred_main_bound`. -/
def mainConst (m : ℕ) (C : ℝ) : ℝ :=
  chainConst m * (C * (6 * C) ^ (m + 1)) * C +
    2 ^ (m + 1) * C * ((m + 1) * ((2 * m) ^ m * (m * m))) * C

/-- **The centred product for the main term** (the part of Propositions 4.7 and 7.4 on `M̂` and `M`).
If the main term has the product structure of `CleanFactor` with `θ^4 ≥ 1/h`, if `F` has maximum
degree `O(ε N)` and if `θ^{m-4} = O(ε)`, then the unrestricted centred sum is `O(w(𝒮) ε)`. -/
theorem centred_main_bound {F : SimpleGraph V} {h : ℝ} {f : Prescription V → ℝ} {B : ℕ} {C θ ε : ℝ}
    (hf : CleanFactor F h f B C θ) (hC : 1 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh : 1 ≤ h)
    (hhN : h ≤ Fintype.card V) (hθh : h⁻¹ ≤ θ ^ 4) (hε : 0 ≤ ε) (hθε : θ ^ (m - 4) ≤ C * ε)
    (hF : ∀ v, (forbDeg F v : ℝ) ≤ C * ε * Fintype.card V)
    {S : Prescription V} {X : Finset V} {x a b : V} (hm : 0 < m) (hB : S.size + 2 * m + 1 ≤ B)
    (hS : S.Within X) (hx : x ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    |(Fintype.card V : ℝ) * sumUnr X (fun c : Links V m => centred h f S x a b c)| ≤
      mainConst m C * (weight h S * ε) := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by linarith
  have hh0 : 0 < h := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hw := weight_nonneg hh0.le S
  have hdom := hf.dominated hh0.le
  set Nr : ℝ := (Fintype.card V : ℝ) with hNr
  set c₁ : ℝ := 2 ^ (m + 1) * (C * (6 * C) ^ (m + 1)) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hterm : ∀ c ∈ univ.filter (fun c : Links V m => Fresh X c),
      |Nr * centred h f S x a b c| ≤
        c₁ * weight h S * (Nr⁻¹ ^ (2 * numLinks c) * θ ^ (m - 4)) +
        if c ∈ forbSeqs F m then 2 ^ (m + 1) * C * weight h S * Nr⁻¹ ^ (2 * numLinks c) else 0 := by
    intro c hc
    have hX := (mem_filter.1 hc).2
    have hpos1 : 0 ≤ c₁ * weight h S * (Nr⁻¹ ^ (2 * numLinks c) * θ ^ (m - 4)) := by positivity
    by_cases hP : IsPacking (univ.image (linkBlock x c))
    · by_cases hcF : c ∈ forbSeqs F m
      · simp only [hcF, ite_true]
        have h1 := hdom.centred_le hC0 hh hhN (x := x) hm hB hS hX ha hb hab
        have h2 : h⁻¹ ^ (m - numLinks c) ≤ 1 :=
          pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hh)
        have h3 : 2 ^ (m + 1) * (C * weight h S * (Nr⁻¹ ^ (2 * numLinks c) *
            h⁻¹ ^ (m - numLinks c))) ≤ 2 ^ (m + 1) * C * weight h S * Nr⁻¹ ^ (2 * numLinks c) := by
          calc _ ≤ 2 ^ (m + 1) * (C * weight h S * (Nr⁻¹ ^ (2 * numLinks c) * 1)) := by gcongr
            _ = _ := by ring
        linarith
      · simp only [hcF, ite_false, add_zero]
        have h1 := centred_clean_le hf hC hθ0 hθ1 hh hhN hm hB hS hX hx ha hb hab hP ?_
        · refine h1.trans ?_
          have h2 : h⁻¹ ^ (m - numLinks c) * θ ^ ((cleanSteps c).card - 3) ≤ θ ^ (m - 4) := by
            have h3 := card_cleanSteps c
            calc _ ≤ (θ ^ 4) ^ (m - numLinks c) * θ ^ ((cleanSteps c).card - 3) := by gcongr
              _ = θ ^ (4 * (m - numLinks c) + ((cleanSteps c).card - 3)) := by
                  rw [← pow_mul, pow_add]
              _ ≤ _ := pow_le_pow_of_le_one hθ0 hθ1 (by omega)
          calc _ = c₁ * weight h S * (Nr⁻¹ ^ (2 * numLinks c) *
                (h⁻¹ ^ (m - numLinks c) * θ ^ ((cleanSteps c).card - 3))) := by rw [hc₁]; ring
            _ ≤ _ := by gcongr
        · intro i hi u v huv hadj
          obtain ⟨k, l, hk, hl, h2, h3⟩ := mem_cleanSteps.1 hi
          refine hcF (mem_filter.2 ⟨mem_univ _, k, l, hk.symm.trans hl, h2, ?_⟩)
          have h4 : step a b c i = s((c k).2, (c l).1) := by
            rw [step]
            congr 1
            · rw [hk, stepL_succ]
            · rw [hl, stepR_castSucc]
          rw [h4] at huv
          rcases Sym2.eq_iff.1 huv with ⟨h5, h6⟩ | ⟨h5, h6⟩
          · rw [h5, h6]; exact hadj
          · rw [h5, h6]; exact hadj.symm
    · have h2 : centred h f S x a b c = 0 := by
        refine sum_eq_zero fun K _ => ?_
        rw [word, hf.zero _ fun hc' => hP hc'.right.packing, mul_zero, mul_zero]
      rw [h2, mul_zero, abs_zero]
      split_ifs <;> positivity
  rw [sumUnr, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_add_distrib, ← mul_sum]
  have h1 := sum_links_le (m := m) hN (univ.filter fun c : Links V m => Fresh X c)
    (g := fun _ => θ ^ (m - 4)) (G := C * ε) (by positivity) fun _ _ => hθε
  have h2 : ∑ c ∈ univ.filter (fun c : Links V m => Fresh X c), (if c ∈ forbSeqs F m then
      2 ^ (m + 1) * C * weight h S * Nr⁻¹ ^ (2 * numLinks c) else 0) ≤
      2 ^ (m + 1) * C * weight h S * ((m + 1) * ((2 * m) ^ m * (m * m)) * (C * ε)) := by
    rw [← sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg (t := forbSeqs F m)
      (fun c hc => (mem_filter.1 hc).2) fun _ _ _ => by positivity).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set Δ : ℕ := ⌊C * ε * Nr⌋₊ with hΔ
    have h3 : ∀ v, forbDeg F v ≤ Δ := fun v => Nat.le_floor (hF v)
    refine (sum_forbSeqs_le h3 (hh.trans hhN)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : (Δ : ℝ) ≤ C * ε * Nr := Nat.floor_le (by positivity)
    calc (Δ : ℝ) * Nr⁻¹ ≤ C * ε * Nr * Nr⁻¹ := by gcongr
      _ = C * ε := by field_simp
  calc _ ≤ c₁ * weight h S * ((m + 1) * (2 * m) ^ m * (C * ε)) + _ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
    _ = _ := by rw [mainConst, chainConst, hc₁]; ring

/-! ### The structure of `M` -/

/-- The degrees of the free pairs add up to `2 |E|`. -/
lemma sum_fdeg {S : Prescription V} (hS : ∀ e ∈ S.free, ¬e.IsDiag) :
    ∑ v, S.fdeg v = 2 * S.free.card := by
  classical
  simp only [fdeg, card_filter]
  rw [sum_comm]
  have h : ∀ e ∈ S.free, ∑ v, (if v ∈ e then 1 else 0) = 2 := by
    intro e he
    rw [← card_filter, ← Sym2.card_toFinset_of_not_isDiag e (hS e he)]
    congr 1
    ext v; simp
  rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_comm]

/-- **`M(𝒮) = O(w(𝒮))`** if all degrees are at most `K h`. -/
lemma mainTerm_le {F : SimpleGraph V} {d : V → ℕ} {K : ℝ} (hh : 0 < meanDeg d)
    (hd : ∀ v, (d v : ℝ) ≤ K * meanDeg d) (hK : 1 ≤ K) (S : Prescription V) :
    0 ≤ mainTerm F d S ∧ mainTerm F d S ≤ K ^ (2 * S.size) * weight (meanDeg d) S := by
  have hK0 : 0 ≤ K := by linarith
  have hw := weight_nonneg hh.le S
  by_cases hc : Compatible F S
  swap
  · rw [mainTerm_of_not_compatible hc]
    exact ⟨le_rfl, by positivity⟩
  have hN : (0 : ℝ) < Fintype.card V := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card V)).eq_or_lt with h | h
    · rw [meanDeg, ← h, div_zero] at hh; exact absurd hh (lt_irrefl _)
    · exact h
  have hD : degSum d = Fintype.card V * meanDeg d := by rw [meanDeg]; field_simp
  have hD0 : 0 < degSum d := by rw [hD]; positivity
  rw [mainTerm_of_compatible hc]
  refine ⟨by positivity, ?_⟩
  have h1 : ∏ v, ((d v).descFactorial (S.fdeg v) : ℝ) ≤ (K * meanDeg d) ^ (2 * S.free.card) := by
    rw [← sum_fdeg hc.proper, ← prod_pow_eq_pow_sum]
    gcongr with v _
    calc ((d v).descFactorial (S.fdeg v) : ℝ) ≤ (d v : ℝ) ^ S.fdeg v := by
          exact_mod_cast Nat.descFactorial_le_pow _ _
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (hd v) _
  calc _ ≤ ((Fintype.card V : ℝ)⁻¹) ^ S.blocks.card * ((degSum d)⁻¹) ^ S.free.card *
        (K * meanDeg d) ^ (2 * S.free.card) := by gcongr
    _ = K ^ (2 * S.free.card) * weight (meanDeg d) S := by
        rw [weight, hD, mul_pow K, pow_mul (meanDeg d), mul_inv, mul_pow, div_pow, inv_pow, inv_pow,
          inv_pow]
        field_simp
        exact pow_right_comm _ _ _
    _ ≤ _ := by
        have h2 : 2 * S.free.card ≤ 2 * S.size := by rw [size]; omega
        gcongr

/-- The factor `d_u d_v / D` of a detached free pair. -/
noncomputable def pairFactor (d : V → ℕ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => (d u : ℝ) * d v / degSum d, fun u v => by
    show (d u : ℝ) * d v / degSum d = (d v : ℝ) * d u / degSum d
    rw [mul_comm (d u : ℝ)]⟩ e

lemma pairFactor_mk (d : V → ℕ) (u v : V) : pairFactor d s(u, v) = (d u : ℝ) * d v / degSum d := rfl

/-- **Detached free pairs multiply `M` by `d_u d_v / D`.** -/
lemma mainTerm_addFree {F : SimpleGraph V} {d : V → ℕ} {T : Prescription V} {E : Finset (Sym2 V)}
    (hT : Compatible F T) (hE : Detached F T E) (R : Finset (Sym2 V)) (hR : R ⊆ E) :
    mainTerm F d (T.addFree R) = mainTerm F d T *
      ∏ e ∈ R, pairFactor d e := by
  induction R using Finset.induction_on with
  | empty =>
    have h : T.addFree ∅ = T := by ext <;> simp [Prescription.addFree]
    rw [h, prod_empty, mul_one]
  | insert e R he ih =>
    have hR' : R ⊆ E := (subset_insert _ _).trans hR
    have heE : e ∈ E := hR (mem_insert_self _ _)
    have h1 : T.addFree (insert e R) = T.addFree R ∪ pair e := by
      ext z
      · simp [Prescription.addFree]
      · simp only [Prescription.addFree, free_union, free_pair, mem_union, mem_insert, mem_singleton]
        tauto
    have h2 := hE.compatible hT hR
    have h0 : ∀ v ∈ e, (T.addFree R).fdeg v = 0 := by
      intro v hv
      rw [fdeg, card_eq_zero, filter_eq_empty_iff]
      intro e' he' hv'
      rcases mem_union.1 he' with h3 | h3
      · exact hE.isolated e heE v hv e' h3 hv'
      · exact he (hE.pairwise e heE e' (hR' h3) v hv hv' ▸ h3)
    have h3 : e ∉ (T.addFree R).free := by
      intro h4
      rcases mem_union.1 h4 with h5 | h5
      · induction e with | _ u v =>
        exact hE.isolated _ heE u (Sym2.mem_mk_left _ _) _ h5 (Sym2.mem_mk_left _ _)
      · exact he h5
    rw [h1] at h2 ⊢
    rw [prod_insert he]
    induction e with | _ u v =>
    rw [mainTerm_union_free h2 h3, ih hR', h0 u (Sym2.mem_mk_left _ _),
      h0 v (Sym2.mem_mk_right _ _), pairFactor_mk]
    simp only [Nat.cast_zero, sub_zero]
    ring

/-- The factor of a detached free pair, normalized by `h`, is `(1 + O(θ)) / N`. -/
lemma pair_factor_close {d : V → ℕ} {C θ : ℝ} (hh : 0 < meanDeg d) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hC : 0 ≤ C) (hd : ∀ v, |(d v : ℝ) - meanDeg d| ≤ C * θ * meanDeg d)
    (hN : (0 : ℝ) < Fintype.card V) (e : Sym2 V) :
    |(meanDeg d)⁻¹ * pairFactor d e - (Fintype.card V : ℝ)⁻¹| ≤
      (C * (C + 2)) * θ * (Fintype.card V : ℝ)⁻¹ := by
  induction e with | _ u v =>
  have hD : degSum d = Fintype.card V * meanDeg d := by rw [meanDeg]; field_simp
  rw [pairFactor_mk, hD]
  set h := meanDeg d
  have h1 : h⁻¹ * ((d u : ℝ) * d v / (Fintype.card V * h)) - (Fintype.card V : ℝ)⁻¹ =
      (((d u : ℝ) - h) * h⁻¹ * (((d v : ℝ) - h) * h⁻¹) + ((d u : ℝ) - h) * h⁻¹ +
        ((d v : ℝ) - h) * h⁻¹) * (Fintype.card V : ℝ)⁻¹ := by
    field_simp; ring
  have h2 : ∀ w, |((d w : ℝ) - h) * h⁻¹| ≤ C * θ := by
    intro w
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hh.le)]
    calc _ ≤ C * θ * h * h⁻¹ := mul_le_mul_of_nonneg_right (hd w) (inv_nonneg.2 hh.le)
      _ = _ := by field_simp
  rw [h1, abs_mul, abs_of_nonneg (inv_nonneg.2 hN.le)]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hN.le)
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul]
  have h3 := mul_le_mul (h2 u) (h2 v) (abs_nonneg _) (by positivity)
  have h4 : C * θ * (C * θ) ≤ C * C * θ := by
    calc _ = C * C * θ * θ := by ring
      _ ≤ C * C * θ * 1 := by gcongr
      _ = _ := by ring
  nlinarith [h2 u, h2 v]

/-- **`M` has the product structure at clean steps,** with a constant polynomial. -/
theorem cleanFactor_mainTerm (F : SimpleGraph V) {d : V → ℕ} {C θ : ℝ} (B : ℕ) (hh : 0 < meanDeg d)
    (hC : 1 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hd : ∀ v, |(d v : ℝ) - meanDeg d| ≤ C * θ * meanDeg d) :
    CleanFactor F (meanDeg d) (mainTerm F d) B (C * (C + 2) + (C + 1) ^ (2 * B)) θ where
  zero S hS := mainTerm_of_not_compatible hS
  factor T E hT hE hB := by
    have hN : (0 : ℝ) < Fintype.card V := by
      rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card V)).eq_or_lt with h | h
      · rw [meanDeg, ← h, div_zero] at hh; exact absurd hh (lt_irrefl _)
      · exact h
    have hw : 0 < weight (meanDeg d) T := by unfold weight; positivity
    have hC0 : 0 ≤ C := by linarith
    have hd' : ∀ v, (d v : ℝ) ≤ (C + 1) * meanDeg d := fun v => by
      have h1 := (abs_le.1 (hd v)).2
      have h2 : C * θ * meanDeg d ≤ C * 1 * meanDeg d := by gcongr
      linarith
    refine ⟨fun e => (meanDeg d)⁻¹ * pairFactor d e, fun _ => mainTerm F d T / weight (meanDeg d) T,
      const_mem _ _, fun e _ => ?_, fun R _ => ?_, fun R hR => ?_⟩
    · refine (pair_factor_close hh hθ0 hθ1 hC0 hd hN e).trans ?_
      have : 0 ≤ (C + 1) ^ (2 * B) * θ * (Fintype.card V : ℝ)⁻¹ := by positivity
      linarith
    · obtain ⟨h1, h2⟩ := mainTerm_le (F := F) hh hd' (by linarith) T
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hw]
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ hw.le)
      have h3 : (C + 1) ^ (2 * T.size) ≤ (C + 1) ^ (2 * B) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have : 0 ≤ C * (C + 2) := by positivity
      linarith
    · rw [mainTerm_addFree hT hE R hR, prod_mul_distrib, prod_const, ← mul_assoc (meanDeg d ^ _),
        ← mul_pow, mul_inv_cancel₀ hh.ne', one_pow, one_mul]
      field_simp

end Clean

/-! ### The centred product for the probabilities -/

section Norm

variable [Fintype V]

open scoped Matrix.Norms.L2Operator

/-- The matching matrix has norm at most one. -/
lemma norm_linkMatrix_le {P : Finset (Finset V)} (hP : IsPacking P) (x : V) (X : Finset V) :
    ‖linkMatrix P x X‖ ≤ 1 := by
  set Q := linkMatrix P x X with hQ
  have h1 : Q.conjTranspose * Q = Matrix.diagonal fun v => ∑ u, Q u v * Q u v := by
    ext v w
    rw [Matrix.mul_apply]
    by_cases hvw : v = w
    · subst hvw
      rw [Matrix.diagonal_apply_eq]
      simp [Matrix.conjTranspose_apply]
    · rw [Matrix.diagonal_apply_ne _ hvw]
      refine sum_eq_zero fun u _ => ?_
      rw [Matrix.conjTranspose_apply]
      by_cases h2 : Q u v = 0
      · simp [h2]
      · by_cases h3 : Q u w = 0
        · simp [h3]
        · exact absurd (linkMatrix_unique hP h2 h3) hvw
  have h2 : ‖Q‖ * ‖Q‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, h1, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg zero_le_one]
    intro v
    have h01 : ∀ u w, Q u w = 0 ∨ Q u w = 1 := fun u w => by
      rw [hQ, linkMatrix]; split_ifs <;> simp
    by_cases h3 : ∃ u, Q u v ≠ 0
    · obtain ⟨u, hu⟩ := h3
      rw [sum_eq_single u]
      · rw [(h01 u v).resolve_left hu]; norm_num
      · intro u' _ hu'
        by_cases h4 : Q u' v = 0
        · rw [h4, mul_zero]
        · refine absurd (linkMatrix_unique hP (x := x) (X := X) (u := v) ?_ ?_) hu'
          · rw [linkMatrix_symm]; exact h4
          · rw [linkMatrix_symm]; exact hu
      · exact fun h => absurd (mem_univ u) h
    · push Not at h3
      rw [sum_eq_zero fun u _ => by rw [h3 u, mul_zero]]; simp
  nlinarith [norm_nonneg Q]

/-- The entry of the alternating product is at most `‖T‖^ℓ`. -/
lemma abs_chain_entry_le {P : Finset (Finset V)} (hP : IsPacking P) (x : V) (X : Finset V)
    (T : Matrix V V ℝ) (n : ℕ) (a b : V) :
    |(T * (linkMatrix P x X * T) ^ n) a b| ≤ ‖T‖ ^ (n + 1) := by
  have h1 : ‖T * (linkMatrix P x X * T) ^ n‖ ≤ ‖T‖ ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      calc _ ≤ ‖T * (linkMatrix P x X * T) ^ n‖ * ‖linkMatrix P x X * T‖ := norm_mul_le _ _
        _ ≤ ‖T‖ ^ (n + 1) * (‖linkMatrix P x X‖ * ‖T‖) :=
            mul_le_mul ih (norm_mul_le _ _) (norm_nonneg _) (by positivity)
        _ ≤ ‖T‖ ^ (n + 1) * (1 * ‖T‖) := by
            have := norm_linkMatrix_le hP x X
            gcongr
        _ = _ := by rw [one_mul, ← pow_succ]
  have h2 := Matrix.norm_apply_le_l2_opNorm (T * (linkMatrix P x X * T) ^ n) a b
  rw [Real.norm_eq_abs] at h2
  exact h2.trans h1

omit [DecidableEq V] in
lemma abs_mul_entry_le {S T : Matrix V V ℝ} {s t : ℝ} (hs : ∀ u v, |S u v| ≤ s)
    (ht : ∀ u v, |T u v| ≤ t) (hs0 : 0 ≤ s) (u v : V) :
    |(S * T) u v| ≤ Fintype.card V * (s * t) := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (s * t) fun w _ => ?_).trans ?_)
  · rw [abs_mul]; exact mul_le_mul (hs u w) (ht w v) (abs_nonneg _) hs0
  · rw [nsmul_eq_mul, card_univ]

/-- The trivial bound for the entry, used on the exceptional packings. -/
lemma abs_chain_entry_le_trivial {T : Matrix V V ℝ} (hT : ∀ u v, |T u v| ≤ 1)
    (P : Finset (Finset V)) (x : V) (X : Finset V) (n : ℕ) (a b : V) :
    |(T * (linkMatrix P x X * T) ^ n) a b| ≤ (Fintype.card V : ℝ) ^ (2 * n) := by
  have hQ : ∀ u v, |linkMatrix P x X u v| ≤ 1 := fun u v => by
    rw [linkMatrix]; split_ifs <;> simp
  induction n generalizing a b with
  | zero => simpa using hT a b
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    have h1 : ∀ u v, |(linkMatrix P x X * T) u v| ≤ Fintype.card V := fun u v =>
      (abs_mul_entry_le hQ hT zero_le_one u v).trans (by simp)
    refine (abs_mul_entry_le (fun u v => ih u v) h1 (by positivity) a b).trans (le_of_eq ?_)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ, pow_succ]; ring

lemma abs_centredMatrix_le {h : ℝ} (hh : 1 ≤ h) (hhN : h ≤ Fintype.card V) (F : SimpleGraph V)
    (P : Finset (Finset V)) (u v : V) : |centredMatrix h F P u v| ≤ 1 := by
  have h1 : 0 ≤ h⁻¹ ∧ h⁻¹ ≤ 1 := ⟨by positivity, inv_le_one_of_one_le₀ hh⟩
  have h2 : 0 ≤ (Fintype.card V : ℝ)⁻¹ ∧ (Fintype.card V : ℝ)⁻¹ ≤ 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (hh.trans hhN)⟩
  rw [centredMatrix, freeMatrix, abs_le]
  by_cases h3 : Holds F P (pair s(u, v))
  · rw [ind_of_holds h3]; constructor <;> linarith
  · rw [ind_of_not_holds h3]; constructor <;> linarith

/-- **The centred product for `ℙ`** (Propositions 4.7 and 7.4). Let `𝒢` be a set of good packings with
`‖A / h - J / N‖ ≤ τ`, and let the others have proportion at most `ν` in `𝒬`. Then the normalized
unrestricted centred sum is at most `N τ^ℓ ℙ(𝒮) + N^{2ℓ-1} ν`. -/
theorem centred_prob_bound {F : SimpleGraph V} {d : V → ℕ} {𝒬 𝒢 : Finset (Finset (Finset V))}
    (h𝒬 : 𝒬 ⊆ host F d) (hne : 𝒬.Nonempty) {h τ ν : ℝ} (hh : 1 ≤ h) (hhN : h ≤ Fintype.card V)
    (hτ0 : 0 ≤ τ) (hτ : ∀ P ∈ 𝒬, P ∈ 𝒢 → ‖centredMatrix h F P‖ ≤ τ)
    (hν : ((𝒬 \ 𝒢).card : ℝ) ≤ ν * 𝒬.card) {n : ℕ} (S : Prescription V) (X : Finset V) (x a b : V) :
    |(Fintype.card V : ℝ) * sumUnr X (fun c : Links V n => centred h (prob F 𝒬) S x a b c)| ≤
      Fintype.card V * τ ^ (n + 1) * prob F 𝒬 S + (Fintype.card V : ℝ) ^ (2 * n + 1) * ν := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by linarith
  have hQ0 : (0 : ℝ) < 𝒬.card := by exact_mod_cast hne.card_pos
  rw [sumUnr_centred_prob, abs_mul, abs_div, abs_of_nonneg hN.le, abs_of_nonneg hQ0.le]
  have h1 : ∀ P ∈ 𝒬, |ind F P S * (centredMatrix h F P * (linkMatrix P x X * centredMatrix h F P) ^ n)
      a b| ≤ ind F P S * τ ^ (n + 1) + if P ∉ 𝒢 then (Fintype.card V : ℝ) ^ (2 * n) else 0 := by
    intro P hP
    have h2 := ind_nonneg F P S
    have h3 : ind F P S ≤ 1 := by
      by_cases h4 : Holds F P S
      · rw [ind_of_holds h4]
      · rw [ind_of_not_holds h4]; exact zero_le_one
    rw [abs_mul, abs_of_nonneg h2]
    by_cases hG : P ∈ 𝒢
    · simp only [hG, not_true_eq_false, ite_false, add_zero]
      exact mul_le_mul_of_nonneg_left ((abs_chain_entry_le (mem_host.1 (h𝒬 hP)).1 x X _ n a b).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hτ P hP hG) _)) h2
    · simp only [hG, not_false_iff, ite_true]
      have h4 := abs_chain_entry_le_trivial (abs_centredMatrix_le hh hhN F P) P x X n a b
      have h5 : 0 ≤ ind F P S * τ ^ (n + 1) := by positivity
      calc _ ≤ 1 * (Fintype.card V : ℝ) ^ (2 * n) := mul_le_mul h3 h4 (abs_nonneg _) zero_le_one
        _ ≤ _ := by linarith
  have h2 := (abs_sum_le_sum_abs (fun P => ind F P S *
    (centredMatrix h F P * (linkMatrix P x X * centredMatrix h F P) ^ n) a b) 𝒬).trans (sum_le_sum h1)
  rw [sum_add_distrib, ← sum_mul, ← sum_filter, sum_const, nsmul_eq_mul, filter_notMem_eq_sdiff] at h2
  calc _ ≤ (Fintype.card V : ℝ) * (((∑ P ∈ 𝒬, ind F P S) * τ ^ (n + 1) +
        (ν * 𝒬.card) * (Fintype.card V : ℝ) ^ (2 * n)) / 𝒬.card) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h2.trans ?_) hQ0.le) hN.le
        gcongr
    _ = _ := by rw [prob, pow_succ (Fintype.card V : ℝ) (2 * n)]; field_simp

end Norm

/-! ### The contraction theorem -/

section Main

variable [Fintype V] {A : ApproxLaw V} {d : V → ℕ} {m B : ℕ} {C η ε δ : ℝ}

/-- The constant of the contraction. -/
def contrConst (n : ℕ) (C κ : ℝ) (B : ℕ) : ℝ :=
  2 ^ (n + 1) * (n * peelConst C κ B) + 2 * C + chainConst n * C

/-- **Contraction along chains** (Proposition 4.7 and (7.10), one statement). Assume the hypotheses
`ContractionHyp`, and let `|𝔡(𝒮)| ≤ C w(𝒮) δ` for all prescriptions of size at most `B`. For chains
with `ℓ = n + 1` free steps at the root `x` with ends `a, b`, whose interior points are distinct and
avoid a set `X` that contains `𝒮`,

`(N / h^ℓ) ∑ 𝔡(𝒮 + chain) = 𝔡(𝒮) + O(w(𝒮) (η δ + ε))`.

The constant depends only on `n`, `C`, `B` and a bound `κ` for `|X| + 2 n`. -/
theorem contraction (H : ContractionHyp A d m B C η ε) (hD : A.BoundedDefect B C δ) (hδ : 0 ≤ δ)
    {n : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hmn : m ≤ n + 1) {S : Prescription V} {X : Finset V}
    {x a b : V} {κ : ℝ} (hB : S.size + 2 * n + 2 ≤ B) (hS : S.Within X) (hx : x ∈ X) (ha : a ∈ X)
    (hb : b ∈ X) (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) (hκ : (X.card : ℝ) + 2 * n ≤ κ) :
    |(Fintype.card V : ℝ) / A.h ^ (n + 1) *
        sumInj X (fun c : Links V n => A.defect (S ∪ chain x a b c ∅)) - A.defect S| ≤
      contrConst n C κ B * (weight A.h S * (η * δ + ε)) := by
  have hh0 : 0 < A.h := zero_lt_one.trans_le H.one_le_h
  have hw := weight_nonneg hh0.le S
  have hC := zero_le_one.trans H.one_le_C
  obtain ⟨he1, he0, he2⟩ := eta_mul_le H hδ
  have hN := H.card_pos
  have h1 : (Fintype.card V : ℝ) / A.h ^ (n + 1) *
      sumInj X (fun c : Links V n => A.defect (S ∪ chain x a b c ∅)) =
      Fintype.card V * sumInj X (fun c : Links V n => word A.h A.defect S x a b c ∅) := by
    simp only [word, card_empty, pow_zero, one_mul, Nat.sub_zero, sumInj_const_mul]
    rw [inv_pow, div_eq_mul_inv, mul_assoc]
  rw [h1, contraction_reduction]
  have hdom : Dominated A.F A.h B A.defect (C * δ) :=
    ⟨H.defect_zero, fun T hT => (hD T hT).trans (le_of_eq (by ring))⟩
  -- the centred product
  have h2 : |(Fintype.card V : ℝ) *
      sumInj X (fun c : Links V n => centred A.h A.defect S x a b c)| ≤
      (2 * C + chainConst n * C) * (weight A.h S * (η * δ + ε)) := by
    rw [sumInj_centred_defect, mul_sub, mul_sub]
    have h3 := H.centred_P n hn hnm hmn S X x a b (by omega) hS hx ha hb hxa hxb hab
    have h4 := H.centred_M n hn hnm hmn S X x a b (by omega) hS hx ha hb hxa hxb hab
    have h5 := hdom.sumRep_le (m := n) (by positivity) H.one_le_h H.h_le_card (x := x) hn (by omega)
      hS ha hb hab
    have h6 : chainConst n * (C * δ * weight A.h S * A.h⁻¹) ≤
        chainConst n * C * (weight A.h S * (η * δ + ε)) := by
      have h7 : δ * A.h⁻¹ ≤ η * δ + ε := by
        calc δ * A.h⁻¹ ≤ δ * η := mul_le_mul_of_nonneg_left H.inv_h_le hδ
          _ = η * δ := mul_comm _ _
          _ ≤ _ := he1
      have := chainConst_nonneg n
      calc _ = chainConst n * C * (weight A.h S * (δ * A.h⁻¹)) := by ring
        _ ≤ _ := by gcongr
    have h8 : C * (weight A.h S * ε) ≤ C * (weight A.h S * (η * δ + ε)) := by gcongr
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    linarith
  -- the words with a dummy step
  have hκ0 : 0 ≤ κ := by
    have h1 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have hpc : 0 ≤ peelConst C κ B := by unfold peelConst; positivity
  have h3 : |∑ K ∈ (univ : Finset (Finset (Fin (n + 1)))).erase ∅, (-1 : ℝ) ^ (K.card + 1) *
      (Fintype.card V * sumInj X (fun c : Links V n => word A.h A.defect S x a b c K) -
        A.defect S)| ≤ 2 ^ (n + 1) * (n * peelConst C κ B) * (weight A.h S * (η * δ + ε)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
      (n * peelConst C κ B * (weight A.h S * (η * δ + ε))) fun K hK => ?_).trans ?_)
    · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact dummy_words H hD hδ n S X x a b K (ne_empty_iff_nonempty.1 (mem_erase.1 hK).1) hB hS hx ha
        hb hxa hxb hκ
    · rw [nsmul_eq_mul]
      have h4 : (((univ : Finset (Finset (Fin (n + 1)))).erase ∅).card : ℝ) ≤ 2 ^ (n + 1) := by
        have h5 := card_le_card (erase_subset ∅ (univ : Finset (Finset (Fin (n + 1)))))
        rw [card_univ, Fintype.card_finset, Fintype.card_fin] at h5
        exact_mod_cast h5
      calc _ ≤ 2 ^ (n + 1) * (n * peelConst C κ B * (weight A.h S * (η * δ + ε))) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = _ := by ring
  refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans (le_of_eq ?_))
  rw [contrConst]; ring

end Main

end StsV4.Local

end
