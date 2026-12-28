module

public import StsV4.Host.Main
public import StsV4.Colour.PaletteBridge
public import StsV4.Three.TwoReserves

/-!
# Theorem 7.1 and Proposition 7.13 without hypotheses

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The last links of Section 7 of *The Asymptotic Number of Steiner Triple Systems* (v5.0,
Concept DOI 10.5281/zenodo.25651760).

* `tupleEquiv`: the tuples of `Colour/Disjoint` are the tuples of `Gap/Irreducible`.
* `schemeMoments`: **Proposition 5.7 for the deletion scheme**, for the three pairs of groups.
* `theorem_7_1_unconditional`: **Theorem 7.1**.
* `proposition_7_13_unconditional`: **Proposition 7.13** for `k = ⌊n^κ⌋`, `H = 3 k`.
* `W_eq_pairW`: the number `W` of `Three/Exchangeable` is the number `pairW` of `Host/Main`.
* `fourth_moment`: `𝔼 (W / w)^4 ≤ 1 + η`, in the form that `Three/TwoReserves` uses.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Host.SchemeBridge

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Host.DeletionBridge StsV4.Colour.PaletteBridge
open StsV4.Prob.Finite (uExp)

/-! ### The two types of tuples -/

section Tuples

variable {X I : Type} [Fintype X] [Fintype I]

/-- The disjoint tuples of `Colour/Disjoint` are those of `Gap/Irreducible`. -/
def tupleEquiv (F : SimpleGraph X) (d : I → X → ℕ) :
    Colour.Disjoint.Tuples d F ≃ Gap.Tuple F d where
  toFun x := ⟨fun i => (x.1 i).1, fun i v => (x.1 i).2.1 v,
    fun i j hij u v h h' => x.2.2 i (mem_univ _) j (mem_univ _) hij u v h h',
    fun i u v h => x.2.1 i (mem_univ _) u v h⟩
  invFun y := ⟨fun i => ⟨y.1 i, fun v => y.2.1 i v, fun _ _ _ h => h⟩,
    fun i _ => y.2.2.2 i, fun i _ j _ hij => y.2.2.1 i j hij⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma neighbour_card (G : SimpleGraph X) [DecidableRel G.Adj] (v : X) :
    (G.neighborFinset v).card = (nbh G v).card := by
  congr 1; ext w; simp [nbh]

lemma forbDeg_eq (G : SimpleGraph X) (v : X) : forbDeg G v = (nbh G v).card := by
  unfold forbDeg nbh; congr!

lemma bounded_of_forbDeg {G : SimpleGraph X} {K : ℕ} (h : ∀ v, forbDeg G v ≤ K) :
    Colour.Disjoint.Bounded G K := fun v => by
  rw [neighbour_card, ← forbDeg_eq]; exact h v

/-- **Proposition 5.7 in the form of `Host/Coloured`:** the moments of `f_i f_{i'}` for the three pairs. -/
theorem pairMoments [DecidableEq X] {F : SimpleGraph X} {D : Option (Fin 3) → X → ℕ}
    {f : Fin 3 → SimpleGraph X → ℝ} {H : Finset X} {K k : ℕ} {c t : ℝ} (ht : 0 < t)
    (h : ∀ l : Fin 3, Colour.Disjoint.Setting H (cut (some l) D) F K k c (t ^ 2))
    (hmom : ∀ i : Fin 3, Colour.Disjoint.PaletteMoments
      (fun G : Colour.Disjoint.Class (D (some i)) => f i G.1) (t ^ 2))
    (hsym : ∀ i : Fin 3, Colour.Disjoint.Invariant H
      (fun G : Colour.Disjoint.Class (D (some i)) => f i G.1)) : PairMoments F D f (36 * t) := by
  have hall : ∀ l : Fin 3, Colour.Disjoint.TupleMoments
      (fun y : Gap.Tuple F (cut (some l) D) => pairF f l y.1) (36 * t) := by
    intro l
    have h3 := Colour.Disjoint.proposition57 ht (h l)
      (i := ⟨some (l + 1), (some_ne l).1⟩) (j := ⟨some (l + 2), (some_ne l).2⟩)
      (fun h => by
        have h4 := Option.some.inj (congrArg Subtype.val h)
        revert h4; revert l; decide)
      (hsym (l + 1)) (hmom (l + 1)) (hsym (l + 2)) (hmom (l + 2))
    constructor
    · rw [← uExp_equiv (tupleEquiv F (cut (some l) D))]
      exact h3.first
    · rw [← uExp_equiv (tupleEquiv F (cut (some l) D))]
      exact h3.second
  exact ⟨fun l => (hall l).first, fun l => (hall l).second⟩

end Tuples

/-! ### Proposition 5.7 for the deletion scheme -/

/-- **The moments of the deletion scheme.** For all large `N`, uniformly in `F`, `d`, the typical degrees, the
sequence `R` and the pattern, the first two moments of `f_i f_{i'}` under `ℚ_l` are `1 + O(δ)`. -/
theorem schemeMoments {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) : SchemeMoments κ := by
  intro c hc δ hδ
  set t : ℝ := min (δ / 36) (1 / 3) with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 / 3 := min_le_right _ _
  have htδ : 36 * t ≤ δ := by linarith [min_le_left (δ / 36) (1 / 3 : ℝ)]
  have ht2 : t ^ 2 ≤ 1 / 8 := by nlinarith
  obtain ⟨N₁, h1⟩ := deletion_range hκ hκ1 hc (show 0 < t ^ 2 by positivity)
  set A : ℕ := ⌈c⌉₊ + 3 with hA
  obtain ⟨N₂, h2⟩ := range_large hκ hκ1 hc
    (max (max 10 (4 * A : ℕ)) (max (max (4 * delConst c : ℕ) (c + 4)) (1 / t ^ 2)))
  refine ⟨max N₁ N₂, ?_⟩
  intro V _ _ hN k F d hR hS f₀ d₀ X hX hXd R π hne
  have g1 := h1 ((le_max_left _ _).trans hN) k F d hR hS f₀ d₀ R π
  obtain ⟨g2, g3⟩ := h2 k _ ((le_max_right _ _).trans hN) hR
  simp only [max_le_iff] at g2
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := g2
  have k10 : 10 ≤ k := by exact_mod_cast a1
  have kA : 4 * A ≤ k := by exact_mod_cast a2
  have kD : 4 * delConst c ≤ k := by exact_mod_cast a3
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hcA : c + 2 ≤ (A : ℝ) - 1 := by
    have := Nat.le_ceil c
    rw [hA]; push_cast; linarith
  have hcard := card_outside_pts R
  have hX' : k ^ 100 ≤ Fintype.card (Out R) := by
    have : Fintype.card (Out R) + 3 * k = Fintype.card V := hcard
    omega
  have hinv : 1 / (k : ℝ) ≤ t ^ 2 := by
    rw [div_le_iff₀ hk0]
    rw [div_le_iff₀ (by positivity)] at a5
    linarith
  obtain ⟨z⟩ := hne
  have hnear : ∀ (j : Option (Fin 3)) (v : Out R),
      |(lists F d R π.1 j v : ℝ) - k| ≤ c + 2 := fun j v => lists_close hS π.2.1 j v
  have hcap : ∀ (j : Option (Fin 3)) (v : Out R), lists F d R π.1 j v ≤ A * k := by
    intro j v
    have h3 := (abs_le.1 (hnear j v)).2
    have h4 : (lists F d R π.1 j v : ℝ) ≤ (A * k : ℕ) := by
      push_cast
      have : (0 : ℝ) ≤ A - 1 := by linarith
      nlinarith
    exact_mod_cast h4
  -- the setting of Proposition 5.7 for the three graphs different from `T_l`
  have key : ∀ l : Fin 3, Colour.Disjoint.Setting (excPts F d d₀ π.1)
      (cut (some l) (lists F d R π.1)) (restrOut R F) (A * k) k (c + 2) (t ^ 2) := by
    intro l
    have hI : Fintype.card (Rest (some l)) = 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_option, Fintype.card_fin,
        Fintype.card_subtype_eq]
    refine Colour.Disjoint.setting_of_size k10 hX' ?_ ?_ (by linarith) (by linarith) hinv ht2 ?_ ?_
      (fun j v => hcap j.1 v) (fun j v => hnear j.1 v) fun j x hx y hy => ?_
    · calc _ ≤ 4 * delConst c * k ^ 2 := card_excPts hS (by omega) hX (fun v hv => (hXd v hv).2) π
        _ ≤ k * k ^ 2 := Nat.mul_le_mul_right _ kD
        _ = k ^ 3 := by ring
    · rw [hI]
      calc A * k + 3 * (A * k) = 4 * A * k := by ring
        _ ≤ k * k := Nat.mul_le_mul_right _ kA
        _ ≤ k * k * k := Nat.le_mul_of_pos_right _ (by omega)
        _ = k ^ 3 := by ring
    · refine bounded_of_forbDeg fun v => ?_
      refine (forbDeg_restr R F v).trans ?_
      have h3 := hS.forb v
      have h4 : (forbDeg F (v : V) : ℝ) ≤ (A * k : ℕ) := by
        push_cast
        refine h3.trans ?_
        gcongr
        linarith
      exact_mod_cast h4
    · intro j
      exact ⟨⟨z.1.1 j.1, fun v => z.2.tuple.1 j.1 v, fun _ _ _ h => h⟩⟩
    · rcases j with ⟨_ | i, hj⟩
      · exact (lists_const hx).1.trans (lists_const hy).1.symm
      · exact ((lists_const hx).2 i).trans ((lists_const hy).2 i).symm
  have hmom : ∀ i : Fin 3, Colour.Disjoint.PaletteMoments
      (fun G : Colour.Disjoint.Class (lists F d R π.1 (some i)) =>
        ((deletionScheme hS f₀ d₀).deletion R).f π i G.1) (t ^ 2) := fun i =>
    ⟨(g1 i).2.2.2.nonneg, (g1 i).2.2.2.mean, (g1 i).2.2.2.second⟩
  have hsym : ∀ i : Fin 3, Colour.Disjoint.Invariant (excPts F d d₀ π.1)
      (fun G : Colour.Disjoint.Class (lists F d R π.1 (some i)) =>
        ((deletionScheme hS f₀ d₀).deletion R).f π i G.1) := by
    intro i G T p hp hT
    change _ = ((deletionScheme hS f₀ d₀).deletion R).f π i T.1
    rw [hT]
    exact (deletion_invariant hS R π i p hp G.1).symm
  exact (pairMoments ht0 key hmom hsym).mono htδ

/-- **Theorem 7.1** (fixed-host local law), without hypotheses: for `0 < κ ≤ 1/200` and `k ≍ N^κ`, under (7.1)
and near-constant degrees, every prescription of bounded size satisfies `ℙ(𝒮) = (1 + O(k / N)) M(𝒮)`. -/
theorem theorem_7_1_unconditional {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) : HostLaw κ :=
  hostLaw hκ hκ1 (schemeMoments hκ hκ1)

/-- **Proposition 7.13**, without hypotheses, for `k = ⌊n^κ⌋`, `H = 3 k` and `N = n - H`. -/
theorem proposition_7_13_unconditional {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (n % 6 = 1 ∨ n % 6 = 3) →
      ∀ (R : Finset (Fin n)) (s : (Fin 3 × Fin ⌊(n : ℝ) ^ κ⌋₊) ≃ R) (τ : ReservePattern R),
      let W := fun T : Gap.PairClass (⊥ : SimpleGraph (Outside R)) (groupDeg s τ 0) (groupDeg s τ 1) =>
        (pairW (groupDeg s τ 2) T.1 : ℝ)
      (∀ T, 0 < W T) ∧ 0 < Gap.mean W ∧ |Gap.mean (fun T => (W T / Gap.mean W) ^ 4) - 1| ≤ ε :=
  proposition_7_13_floor hκ hκ1 (theorem_7_1_unconditional hκ hκ1) hε

/-! ### The two versions of `W` -/

section Weight

open StsV4.Three

variable {n k : ℕ} {R : Finset (Fin n)} (s : Exchangeable.Split R k) (τ : ReservePattern R)

lemma card_K (i : Fin 3) (v : Outside R) : (Exchangeable.K s τ i v).card = groupDeg s τ i v := by
  unfold Exchangeable.K groupDeg; congr!

lemma natCard_nbh {X : Type} [Fintype X] (T : SimpleGraph X) (v : X) :
    Nat.card (T.neighborSet v) = (nbh T v).card := by
  classical
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  exact neighbour_card T v

/-- The pairs of `Three/Exchangeable` are the pairs of `Gap/Switching`. -/
def pairsEquiv : Exchangeable.Q s τ ≃
    Gap.PairClass (⊥ : SimpleGraph (Outside R)) (groupDeg s τ 0) (groupDeg s τ 1) where
  toFun p := ⟨(p.1.1.1, p.1.2.1),
    ⟨fun v => (natCard_nbh _ v).symm.trans ((p.1.1.2 v).trans (card_K s τ 0 v)),
      fun v => (natCard_nbh _ v).symm.trans ((p.1.2.2 v).trans (card_K s τ 1 v))⟩,
    fun u v h h' => p.2 u v ⟨h, h'⟩, fun _ _ _ h => h, fun _ _ _ h => h⟩
  invFun T := ⟨(⟨T.1.1, fun v => (natCard_nbh _ v).trans ((T.2.1.1 v).trans (card_K s τ 0 v).symm)⟩,
    ⟨T.1.2, fun v => (natCard_nbh _ v).trans ((T.2.1.2 v).trans (card_K s τ 1 v).symm)⟩),
    fun u v h => T.2.2.1 u v h.1 h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma eligible_iff (p : Exchangeable.Q s τ) (P : Exchangeable.Pack R) :
    Exchangeable.eligible s τ p P ↔ P.1 ∈ host (p.1.1.1 ⊔ p.1.2.1) (groupDeg s τ 2) := by
  have h1 : Exchangeable.leftover s τ p P = freeLeave (p.1.1.1 ⊔ p.1.2.1) P.1 := by
    ext u v
    change _ ∧ _ ∧ _ ↔ _ ∧ ¬(_ ∨ _)
    rw [not_or]
  unfold Exchangeable.eligible
  rw [mem_host, h1]
  refine ⟨fun h => ⟨P.2.1, fun u v h' => h.1 u v h', fun v => ?_⟩,
    fun h => ⟨fun u v h' => h.2.1 h', fun v => ?_⟩⟩
  · rw [← card_K s τ 2 v, ← h.2 v, natCard_nbh]; unfold freeDeg nbh; congr!
  · rw [card_K, ← h.2.2 v, natCard_nbh]; unfold freeDeg nbh; congr!

/-- A packing counted by `pairW` has the leave degrees `d^*`, hence it is at the level `I`. -/
lemma card_of_mem_host (p : Exchangeable.Q s τ) {P : Finset (Finset (Outside R))}
    (h : P ∈ host (p.1.1.1 ⊔ p.1.2.1) (groupDeg s τ 2)) :
    P.card = level (Fintype.card (Outside R)) R.card := by
  classical
  obtain ⟨h1, h2, h3⟩ := mem_host.1 h
  refine card_eq_level (τ := τ) h1 fun v => ?_
  have h4 := forbDeg_pair (pairsEquiv s τ p) v
  have h5 := sum_groupDeg s τ v
  rw [Fin.sum_univ_three, ← h3 v] at h5
  rw [← h5, ← h4]
  have h6 : (nbh (leaveGraph P) v) = nbh ((pairsEquiv s τ p).1.1 ⊔ (pairsEquiv s τ p).1.2) v ∪
      nbh (freeLeave (p.1.1.1 ⊔ p.1.2.1) P) v := by
    ext w
    simp only [mem_union, mem_nbh]
    constructor
    · intro h
      by_cases h' : (p.1.1.1 ⊔ p.1.2.1).Adj v w
      · exact Or.inl h'
      · exact Or.inr ⟨h, h'⟩
    · rintro (h' | h')
      · exact h2 h'
      · exact h'.1
  have h7 : Disjoint (nbh ((pairsEquiv s τ p).1.1 ⊔ (pairsEquiv s τ p).1.2) v)
      (nbh (freeLeave (p.1.1.1 ⊔ p.1.2.1) P) v) :=
    disjoint_left.2 fun w h h' => (mem_nbh.1 h').2 (mem_nbh.1 h)
  have h8 : leaveDeg P v = (nbh (leaveGraph P) v).card := by
    rw [leaveDeg, ← SimpleGraph.card_neighborFinset_eq_degree]; exact neighbour_card _ v
  rw [h8, h6, card_union_of_disjoint h7, forbDeg_eq]
  congr 1

/-- **The two versions of `W` agree:** the number of decompositions over a pair `(T_1, T_2)` in
`Three/Exchangeable` is the number `|Ω(T_1 + T_2, d^{(3)})|` in `Host/Main`. -/
theorem W_eq_pairW (p : Exchangeable.Q s τ) :
    Exchangeable.W s τ p = (pairW (groupDeg s τ 2) (pairsEquiv s τ p).1 : ℝ) := by
  classical
  rw [Exchangeable.W_packings, pairW]
  congr 1
  refine card_bij (fun P _ => P.1) (fun P hP => (eligible_iff s τ p P).1 (mem_filter.1 hP).2)
    (fun P _ P' _ h => Subtype.ext h) fun P hP => ?_
  have h1 : P ∈ host (p.1.1.1 ⊔ p.1.2.1) (groupDeg s τ 2) := hP
  exact ⟨⟨P, (mem_host.1 h1).1, card_of_mem_host s τ p h1⟩,
    mem_filter.2 ⟨mem_univ _, (eligible_iff s τ p _).2 h1⟩, rfl⟩

lemma w_eq_mean : Exchangeable.w s τ = Gap.mean fun T : Gap.PairClass (⊥ : SimpleGraph (Outside R))
    (groupDeg s τ 0) (groupDeg s τ 1) => (pairW (groupDeg s τ 2) T.1 : ℝ) := by
  rw [Exchangeable.w, funext (W_eq_pairW s τ)]
  exact uExp_equiv (pairsEquiv s τ) fun T => (pairW (groupDeg s τ 2) T.1 : ℝ)

/-- The fourth moment of `g = W / w` is the one of Proposition 7.13. -/
theorem fourth_eq : uExp (fun p => Reduction.g s τ p ^ 4) =
    Gap.mean fun T : Gap.PairClass (⊥ : SimpleGraph (Outside R)) (groupDeg s τ 0) (groupDeg s τ 1) =>
      ((pairW (groupDeg s τ 2) T.1 : ℝ) / Gap.mean fun T : Gap.PairClass (⊥ : SimpleGraph (Outside R))
        (groupDeg s τ 0) (groupDeg s τ 1) => (pairW (groupDeg s τ 2) T.1 : ℝ)) ^ 4 := by
  unfold Reduction.g
  simp only [W_eq_pairW, w_eq_mean]
  exact uExp_equiv (pairsEquiv s τ) fun T => ((pairW (groupDeg s τ 2) T.1 : ℝ) / _) ^ 4

end Weight

/-- **The host input of Section 6:** for all large admissible `n`, `k = ⌊n^κ⌋` and `H = 3 k`, uniformly over the
reserves, their groupings and their patterns, `W > 0` on all pairs, `w > 0` and `𝔼 (W / w)^4 ≤ 1 + η`. -/
theorem fourth_moment {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (n % 6 = 1 ∨ n % 6 = 3) →
      ∀ (R : Finset (Fin n)) (s : Three.Exchangeable.Split R ⌊(n : ℝ) ^ κ⌋₊) (τ : ReservePattern R),
        (∀ p, 0 < Three.Exchangeable.W s τ p) ∧ 0 < Three.Exchangeable.w s τ ∧
          uExp (fun p => Three.Reduction.g s τ p ^ 4) ≤ 1 + η := by
  obtain ⟨N₀, h⟩ := proposition_7_13_unconditional hκ hκ1 hη
  refine ⟨N₀, fun n hn ha R s τ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h n hn ha R s τ
  refine ⟨fun p => ?_, ?_, ?_⟩
  · rw [W_eq_pairW]; exact h1 _
  · rw [w_eq_mean]; exact h2
  · rw [fourth_eq]; linarith [(abs_le.1 h3).2]

end StsV4.Host.SchemeBridge

end
