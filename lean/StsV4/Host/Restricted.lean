module

public import StsV4.Host.Smoothing
public import StsV4.Pinning.Marginals

/-!
# The local law under the tests

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Section 7.4 of *The Asymptotic Number of Steiner Triple Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760).

* `Counts.edge_low`, `Counts.edge_up`, `Counts.block_low`, `Counts.block_up`: the numbers of forward and
  reverse configurations of the two comparisons in one packing.
* `crude_edge`, `crude_block`, `crude_bound`, `crude_host`: **the crude bound** `ℙ(𝒮) = O(w(𝒮))`.
* `norm_centred`: `‖A / h - J / N‖ = O(k^{-1/10} log N)`.
* `local_law_scale`, `proposition_7_4`: **Proposition 7.4**. All hypotheses of
  `Pinning.host_local_law` are discharged.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Host
open Finset StsV4.Local StsV4.Local.Prescription StsV4.Local.Interior

/-! ### The number of toggles in one packing -/

section Toggles

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {P : Finset (Finset V)} {n : ℕ}

lemma ind_pair_eq (u v : V) : ind F P (pair s(u, v)) = adj (freeLeave F P) u v := freeMatrix_eq F P u v

lemma ind_block_eq (x u v : V) : ind F P (block {x, u, v}) = blk P x u v := by
  by_cases h : ({x, u, v} : Finset V) ∈ P
  · rw [blk_of h, ind_of_holds (holds_block.2 h)]
  · rw [blk_of_not h, ind_of_not_holds fun h' => h (holds_block.1 h')]

/-- The number of paths of a toggle at `x` from `a` to `b`, with the interior outside `Y`. -/
noncomputable def pathCount (F : SimpleGraph V) (P : Finset (Finset V)) (n : ℕ) (Y : Finset V)
    (x a b : V) : ℝ := ∑ I ∈ interiors Y n, ind F P (pathPre x a b I)

lemma pathCount_eq (Y : Finset V) (x a b : V) : pathCount F P n Y x a b =
    ∑ u ∈ Yᶜ, blk P x b u * chains F P n (insert u Y) x a u := by
  rw [pathCount, sum_interiors_eq]
  refine sum_congr rfl fun u _ => ?_
  simp only [pathPre_ofLinks, ind_union, ind_block_eq]
  exact (mul_sum _ _ _).symm

lemma sum_toggle (Y : Finset V) (x a b : V) : ∑ I ∈ interiors Y n, ind F P (toggle x a b I) =
    adj (freeLeave F P) x a * pathCount F P n Y x a b := by
  simp only [toggle_eq, ind_union, ind_pair_eq, ← mul_sum]
  rfl

lemma interiors_anti {Y Y' : Finset V} (h : Y ⊆ Y') : interiors Y' n ⊆ interiors Y n := by
  intro I hI
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_interiors.1 hI
  exact mem_interiors.2 ⟨h1, h2, h3, fun k hk => h4 k (h hk), fun i hi => h5 i (h hi)⟩

lemma notMem_points {Y : Finset V} {I : Interior V n} (hI : I ∈ interiors Y n) {v : V} (hv : v ∈ Y) :
    v ∉ I.points := by
  obtain ⟨-, -, -, h4, h5⟩ := mem_interiors.1 hI
  intro h
  rcases mem_union.1 h with h | h
  · obtain ⟨k, -, rfl⟩ := mem_image.1 h; exact h4 k hv
  · obtain ⟨i, -, rfl⟩ := mem_image.1 h; exact h5 i hv

/-- The counts for one packing that passes the tests. Here `Λ = k^{m+2} / N` is the number of chains
with `m + 1` links, and `Λ'` that of the chains with `m` links. -/
structure Counts (F : SimpleGraph V) (P : Finset (Finset V)) (k : ℝ) (m b₀ : ℕ) (Λ Λ' : ℝ) : Prop where
  packing : IsPacking P
  L0 : 0 ≤ Λ
  L0' : 0 ≤ Λ'
  deg : ∀ u, ∑ v, adj (freeLeave F P) u v ≤ 2 * k
  up : ∀ x X, x ∈ X → X.card ≤ b₀ → ∀ u v, u ≠ x → v ≠ x → chains F P (m + 1) X x u v ≤ 2 * Λ
  low : ∀ x X, x ∈ X → X.card ≤ b₀ → ∀ u v, u ≠ x → v ≠ x → Λ / 2 ≤ chains F P (m + 1) X x u v
  up' : ∀ x X, x ∈ X → X.card ≤ b₀ → ∀ u v, u ≠ x → v ≠ x → chains F P m X x u v ≤ 2 * Λ'
  all : ∀ x X, x ∈ X → X.card ≤ b₀ → (Fintype.card V : ℝ) / 2 ≤ (matched P x X).card
  row : ∀ x X, x ∈ X → X.card ≤ b₀ → ∀ u, u ≠ x →
    k / 2 ≤ ((nbh (freeLeave F P) u ∩ matched P x X).card : ℝ)

namespace Counts

variable {k Λ Λ' : ℝ} {m b₀ : ℕ} (H : Counts F P k m b₀ Λ Λ')
include H

lemma path_le_aux {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (up : ∀ x X, x ∈ X → X.card ≤ b₀ → ∀ u v, u ≠ x → v ≠ x → chains F P n X x u v ≤ L)
    {Y : Finset V} {x a b : V} (hx : x ∈ Y) (hY : Y.card + 1 ≤ b₀) (ha : a ≠ x) :
    pathCount F P n Y x a b ≤ L := by
  rw [pathCount_eq]
  calc _ ≤ ∑ u ∈ Yᶜ, blk P x b u * L := by
        refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (blk_nonneg _ _ _)
        exact up x _ (mem_insert_of_mem hx) ((card_insert_le _ _).trans hY) a u ha
          fun h => mem_compl.1 hu (h ▸ hx)
    _ = (∑ u ∈ Yᶜ, blk P x b u) * L := (sum_mul _ _ _).symm
    _ ≤ 1 * L := by
        refine mul_le_mul_of_nonneg_right ?_ hL
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => blk_nonneg _ _ _).trans
          (sum_blk_le H.packing x b)
    _ = L := one_mul L

lemma path_le {Y : Finset V} {x a b : V} (hx : x ∈ Y) (hY : Y.card + 1 ≤ b₀) (ha : a ≠ x) :
    pathCount F P (m + 1) Y x a b ≤ 2 * Λ := H.path_le_aux (by linarith [H.L0]) H.up hx hY ha

lemma path_le' {Y : Finset V} {x a b : V} (hx : x ∈ Y) (hY : Y.card + 1 ≤ b₀) (ha : a ≠ x) :
    pathCount F P m Y x a b ≤ 2 * Λ' := H.path_le_aux (by linarith [H.L0']) H.up' hx hY ha

lemma le_path {Y : Finset V} {x a b u : V} (hx : x ∈ Y) (hY : Y.card + 1 ≤ b₀) (ha : a ≠ x)
    (hb : ({x, b, u} : Finset V) ∈ P) (hu : u ∉ Y) : Λ / 2 ≤ pathCount F P (m + 1) Y x a b := by
  rw [pathCount_eq]
  calc Λ / 2 ≤ blk P x b u * chains F P (m + 1) (insert u Y) x a u := by
        rw [blk_of hb, one_mul]
        exact H.low x _ (mem_insert_of_mem hx) ((card_insert_le _ _).trans hY) a u ha
          fun h => hu (h ▸ hx)
    _ ≤ _ := single_le_sum (f := fun u => blk P x b u * chains F P (m + 1) (insert u Y) x a u)
        (fun u _ => mul_nonneg (blk_nonneg _ _ _) (chains_nonneg _ _ _ _ _)) (mem_compl.2 hu)

lemma toggles_le {Y : Finset V} {x a b : V} (hx : x ∈ Y) (hY : Y.card + 1 ≤ b₀) :
    ∑ I ∈ interiors Y (m + 1), ind F P (toggle x a b I) ≤ adj (freeLeave F P) x a * (2 * Λ) := by
  rw [sum_toggle]
  by_cases h : (freeLeave F P).Adj x a
  · exact mul_le_mul_of_nonneg_left (H.path_le hx hY h.ne') (adj_nonneg _ _ _)
  · rw [adj_of_not h, zero_mul, zero_mul]

/-- **Forward configurations of the edge comparison** in a packing with the free pair `xa`. -/
lemma edge_low {X : Finset V} {x a : V} (hx : x ∈ X) (ha : a ∈ X) (hxa : (freeLeave F P).Adj x a)
    (hX : X.card + 2 * m + 8 ≤ b₀) (hk : 0 ≤ k) :
    Fintype.card V / 2 * (k / 2 * (Λ / 2) ^ 2) ≤
      ∑ b ∈ Xᶜ, ∑ y ∈ (insert b X)ᶜ, ∑ I ∈ interiors (insert y (insert b X)) (m + 1),
        ∑ J ∈ interiors (insert y (insert b X) ∪ I.points) (m + 1),
          ind F P (toggle x a b I) * ind F P (toggle y b a J) := by
  classical
  have hΛ := H.L0
  have hnn : ∀ (b y : V) (I : Interior V (m + 1)), 0 ≤
      ∑ J ∈ interiors (insert y (insert b X) ∪ I.points) (m + 1),
        ind F P (toggle x a b I) * ind F P (toggle y b a J) := fun b y I =>
    sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _ _ _) (ind_nonneg _ _ _)
  -- one pair `(b, y)`
  have key : ∀ b ∈ matched P x X, ∃ S : Finset V, S ⊆ (insert b X)ᶜ ∧ k / 2 ≤ (S.card : ℝ) ∧
      ∀ y ∈ S, (Λ / 2) ^ 2 ≤ ∑ I ∈ interiors (insert y (insert b X)) (m + 1),
        ∑ J ∈ interiors (insert y (insert b X) ∪ I.points) (m + 1),
          ind F P (toggle x a b I) * ind F P (toggle y b a J) := by
    intro b hb
    obtain ⟨b', hb'⟩ := mem_matched.1 hb
    obtain ⟨hbP, hbX, hbX'⟩ := link_ne_zero.1 hb'
    obtain ⟨-, -, hbb'⟩ := ne_of_card_triple (H.packing.1 _ hbP)
    set X' := insert b' (insert b X) with hX'
    have haX' : a ∈ X' := by simp [hX', ha]
    have hcX' : X'.card ≤ X.card + 2 := by
      refine (card_insert_le _ _).trans ?_
      have := card_insert_le b X
      omega
    have hba : b ≠ a := fun h => hbX (h ▸ ha)
    refine ⟨nbh (freeLeave F P) b ∩ matched P a X', ?_, H.row a X' haX' (by omega) b hba, ?_⟩
    · intro y hy
      obtain ⟨v, hv⟩ := mem_matched.1 (mem_inter.1 hy).2
      rw [mem_compl]
      exact fun h => (link_ne_zero.1 hv).2.1 (mem_insert_of_mem h)
    · intro y hy
      obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
      obtain ⟨a', ha'⟩ := mem_matched.1 hy2
      obtain ⟨haP, hyX', haX''⟩ := link_ne_zero.1 ha'
      obtain ⟨hay, haa', hya'⟩ := ne_of_card_triple (H.packing.1 _ haP)
      have haP' : ({y, a, a'} : Finset V) ∈ P := by rwa [insert_comm]
      simp only [hX', mem_insert, not_or] at hyX' haX''
      set Y := insert y (insert b X) with hY
      have hYc : Y.card ≤ X.card + 2 := by
        refine (card_insert_le _ _).trans ?_
        have := card_insert_le b X
        omega
      have hxY : x ∈ insert a' Y := by simp [hY, hx]
      have hb'Y : b' ∉ insert a' Y := by
        simp only [hY, mem_insert, not_or]
        exact ⟨Ne.symm haX''.1, Ne.symm hyX'.1, hbb'.symm, hbX'⟩
      have h1 : Λ / 2 ≤ pathCount F P (m + 1) (insert a' Y) x a b :=
        H.le_path hxY (by have := card_insert_le a' Y; omega) hxa.ne' hbP hb'Y
      calc (Λ / 2) ^ 2 ≤ pathCount F P (m + 1) (insert a' Y) x a b * (Λ / 2) := by
            rw [sq]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ∑ I ∈ interiors (insert a' Y) (m + 1), ind F P (toggle x a b I) * (Λ / 2) := by
            rw [← sum_mul, sum_toggle, adj_of hxa, one_mul]
        _ ≤ ∑ I ∈ interiors (insert a' Y) (m + 1), ∑ J ∈ interiors (Y ∪ I.points) (m + 1),
              ind F P (toggle x a b I) * ind F P (toggle y b a J) := by
            refine sum_le_sum fun I hI => ?_
            rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _ _ _)
            rw [sum_toggle, adj_of (mem_nbh.1 hy1).symm, one_mul]
            refine H.le_path (u := a') ?_ ?_ (mem_nbh.1 hy1).ne haP' ?_
            · exact mem_union_left _ (mem_insert_self _ _)
            · have h2 := card_union_le Y I.points
              have h3 := I.card_points_le
              omega
            · rw [mem_union, not_or]
              refine ⟨?_, notMem_points hI (mem_insert_self _ _)⟩
              simp only [hY, mem_insert, not_or]
              exact ⟨hya'.symm, haX''.2.1, haX''.2.2⟩
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (interiors_anti (subset_insert _ _))
            fun I _ _ => hnn b y I
  calc _ ≤ (matched P x X).card * (k / 2 * (Λ / 2) ^ 2) :=
        mul_le_mul_of_nonneg_right (H.all x X hx (by omega)) (by positivity)
    _ = ∑ _b ∈ matched P x X, k / 2 * (Λ / 2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ matched P x X, ∑ y ∈ (insert b X)ᶜ, ∑ I ∈ interiors (insert y (insert b X)) (m + 1),
        ∑ J ∈ interiors (insert y (insert b X) ∪ I.points) (m + 1),
          ind F P (toggle x a b I) * ind F P (toggle y b a J) := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨S, h1, h2, h3⟩ := key b hb
        calc _ ≤ (S.card : ℝ) * (Λ / 2) ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = ∑ _y ∈ S, (Λ / 2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := sum_le_sum h3
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg h1 fun y _ _ => sum_nonneg fun I _ => hnn b y I
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun b _ _ =>
          sum_nonneg fun y _ => sum_nonneg fun I _ => hnn b y I
        obtain ⟨b', hb'⟩ := mem_matched.1 hb
        exact mem_compl.2 (link_ne_zero.1 hb').2.1

/-- **Reverse configurations of the edge comparison.** -/
lemma edge_up {X : Finset V} {x a : V} (hx : x ∈ X) (hX : X.card + 2 * m + 8 ≤ b₀) (hk : 0 ≤ k) :
    ∑ b ∈ Xᶜ, ∑ y ∈ (insert b X)ᶜ, ∑ I ∈ interiors (insert y (insert b X)) (m + 1),
        ∑ J ∈ interiors (insert y (insert b X) ∪ I.points) (m + 1),
          ind F P (toggle x b a I) * ind F P (toggle y a b J) ≤ (2 * k) ^ 2 * (2 * Λ) ^ 2 := by
  have hΛ := H.L0
  set A := freeLeave F P with hA
  have h1 : ∀ b y, ∑ I ∈ interiors (insert y (insert b X)) (m + 1),
      ∑ J ∈ interiors (insert y (insert b X) ∪ I.points) (m + 1),
        ind F P (toggle x b a I) * ind F P (toggle y a b J) ≤
      adj A x b * adj A a y * (2 * Λ) ^ 2 := by
    intro b y
    set Y := insert y (insert b X) with hY
    have hYc : Y.card ≤ X.card + 2 := by
      refine (card_insert_le _ _).trans ?_
      have := card_insert_le b X
      omega
    calc _ ≤ ∑ I ∈ interiors Y (m + 1), ind F P (toggle x b a I) * (adj A y a * (2 * Λ)) := by
          refine sum_le_sum fun I _ => ?_
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left (H.toggles_le (by simp [hY]) ?_) (ind_nonneg _ _ _)
          have h2 := card_union_le Y I.points
          have h3 := I.card_points_le
          omega
      _ ≤ adj A x b * (2 * Λ) * (adj A y a * (2 * Λ)) := by
          rw [← sum_mul]
          refine mul_le_mul_of_nonneg_right (H.toggles_le (by simp [hY, hx]) (by omega)) ?_
          exact mul_nonneg (adj_nonneg _ _ _) (by linarith)
      _ = _ := by rw [adj_symm A y a]; ring
  calc _ ≤ ∑ b, ∑ y, adj A x b * adj A a y * (2 * Λ) ^ 2 := by
        have hnn : ∀ b y, 0 ≤ adj A x b * adj A a y * (2 * Λ) ^ 2 := fun b y =>
          mul_nonneg (mul_nonneg (adj_nonneg _ _ _) (adj_nonneg _ _ _)) (sq_nonneg _)
        refine (sum_le_sum fun b _ => (sum_le_sum fun y _ => h1 b y).trans
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hnn b y)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => sum_nonneg fun y _ => hnn b y
    _ = (∑ b, adj A x b) * (∑ y, adj A a y) * (2 * Λ) ^ 2 := by
        simp only [← sum_mul, ← mul_sum]
    _ ≤ (2 * k) * (2 * k) * (2 * Λ) ^ 2 := by
        have h2 := H.deg x
        have h3 := H.deg a
        have h4 : 0 ≤ ∑ y, adj A a y := sum_nonneg fun _ _ => adj_nonneg _ _ _
        gcongr
    _ = _ := by ring

/-- **Forward configurations of the block comparison** in a packing with the block `xbc`. -/
lemma block_low {X : Finset V} {x b c : V} (hx : x ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hbc : ({x, b, c} : Finset V) ∈ P) (hX : X.card + 2 * m + 8 ≤ b₀) (hk : 0 ≤ k) :
    (k / 2 - X.card) * (k / 2 * (Λ / 2) ^ 2) ≤
      ∑ a ∈ Xᶜ, ∑ y ∈ (insert a X)ᶜ, sumInj (insert y (insert a X)) fun l : Links V (m + 1) =>
        ∑ J ∈ interiors (insert y (insert a X) ∪ (ofLinks l c).points) (m + 1),
          ind F P (toggle x a b (ofLinks l c)) * ind F P (toggle y b a J) := by
  classical
  have hΛ := H.L0
  set A := freeLeave F P with hA
  obtain ⟨-, hxc, -⟩ := ne_of_card_triple (H.packing.1 _ hbc)
  have hnn : ∀ (a y : V) (l : Links V (m + 1)), 0 ≤
      ∑ J ∈ interiors (insert y (insert a X) ∪ (ofLinks l c).points) (m + 1),
        ind F P (toggle x a b (ofLinks l c)) * ind F P (toggle y b a J) := fun a y l =>
    sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _ _ _) (ind_nonneg _ _ _)
  have hnn' : ∀ (a y : V), 0 ≤ sumInj (insert y (insert a X)) fun l : Links V (m + 1) =>
      ∑ J ∈ interiors (insert y (insert a X) ∪ (ofLinks l c).points) (m + 1),
        ind F P (toggle x a b (ofLinks l c)) * ind F P (toggle y b a J) := fun a y =>
    sum_nonneg fun l _ => hnn a y l
  have key : ∀ a ∈ nbh A x \ X, k / 2 * (Λ / 2) ^ 2 ≤ ∑ y ∈ (insert a X)ᶜ,
      sumInj (insert y (insert a X)) fun l : Links V (m + 1) =>
        ∑ J ∈ interiors (insert y (insert a X) ∪ (ofLinks l c).points) (m + 1),
          ind F P (toggle x a b (ofLinks l c)) * ind F P (toggle y b a J) := by
    intro a ha
    obtain ⟨hxa, haX⟩ := mem_sdiff.1 ha
    have hxa' : A.Adj x a := mem_nbh.1 hxa
    have hba : b ≠ a := fun h => haX (h ▸ hb)
    have hXc := card_insert_le a X
    set S := nbh A b ∩ matched P a (insert a X) with hS
    have hSc : k / 2 ≤ (S.card : ℝ) := H.row a _ (mem_insert_self _ _) (by omega) b hba
    have hSX : S ⊆ (insert a X)ᶜ := by
      intro y hy
      obtain ⟨v, hv⟩ := mem_matched.1 (mem_inter.1 hy).2
      exact mem_compl.2 (link_ne_zero.1 hv).2.1
    calc _ ≤ (S.card : ℝ) * (Λ / 2) ^ 2 := mul_le_mul_of_nonneg_right hSc (by positivity)
      _ = ∑ _y ∈ S, (Λ / 2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine sum_le_sum fun y hy => ?_
          obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
          obtain ⟨a', ha'⟩ := mem_matched.1 hy2
          obtain ⟨haP, hyX', haX'⟩ := link_ne_zero.1 ha'
          obtain ⟨hay, haa', hya'⟩ := ne_of_card_triple (H.packing.1 _ haP)
          have haP' : ({y, a, a'} : Finset V) ∈ P := by rwa [insert_comm]
          set Y := insert y (insert a X) with hY
          have hYc : Y.card ≤ X.card + 2 := by
            refine (card_insert_le _ _).trans ?_
            omega
          have hxY : x ∈ insert a' Y := by simp [hY, hx]
          have h1 : Λ / 2 ≤ chains F P (m + 1) (insert a' Y) x a c :=
            H.low x _ hxY (by have := card_insert_le a' Y; omega) a c hxa'.ne' hxc.symm
          have hI : ∀ l : Links V (m + 1), ind F P (toggle x a b (ofLinks l c)) =
              ind F P (chain x a c l ∅) := by
            intro l
            rw [toggle_eq, pathPre_ofLinks, ind_union, ind_union, ind_pair_eq, adj_of hxa', one_mul,
              ind_block_eq, blk_of hbc, one_mul]
          calc (Λ / 2) ^ 2 ≤ chains F P (m + 1) (insert a' Y) x a c * (Λ / 2) := by
                rw [sq]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = sumInj (insert a' Y) fun l : Links V (m + 1) =>
                  ind F P (toggle x a b (ofLinks l c)) * (Λ / 2) := by
                simp only [hI]
                exact sum_mul _ _ _
            _ ≤ sumInj (insert a' Y) fun l : Links V (m + 1) =>
                  ∑ J ∈ interiors (Y ∪ (ofLinks l c).points) (m + 1),
                    ind F P (toggle x a b (ofLinks l c)) * ind F P (toggle y b a J) := by
                refine sum_le_sum fun l hl => ?_
                obtain ⟨-, hl1, hl2⟩ := mem_filter.1 hl
                by_cases hch : Holds F P (chain x a c l ∅)
                swap
                · rw [hI, ind_of_not_holds hch, zero_mul]
                  exact sum_nonneg fun _ _ => by rw [zero_mul]
                rw [← mul_sum]
                refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _ _ _)
                rw [sum_toggle, adj_of (mem_nbh.1 hy1).symm, one_mul]
                refine H.le_path (u := a') ?_ ?_ (mem_nbh.1 hy1).ne haP' ?_
                · exact mem_union_left _ (mem_insert_self _ _)
                · have h2 := card_union_le Y (ofLinks l c).points
                  have h3 := (ofLinks l c).card_points_le
                  omega
                · rw [mem_union, not_or]
                  constructor
                  · simp only [hY, mem_insert, not_or] at haX' ⊢
                    exact ⟨hya'.symm, haX'.1, haX'.2⟩
                  · intro h
                    have hca : c ≠ a' := fun e => haX' (mem_insert_of_mem (e ▸ hc))
                    rcases mem_union.1 h with h | h
                    · obtain ⟨i, -, hi⟩ := mem_image.1 h
                      rcases stepR_cases c l i with ⟨-, h2⟩ | ⟨j, -, h2⟩
                      · exact hca (h2.symm.trans hi)
                      · exact (hl1 j).1 (by rw [← h2]; rw [show stepR c l i = a' from hi]; simp)
                    · obtain ⟨i, -, hi⟩ := mem_image.1 h
                      exact (hl1 i).2 (by rw [show (l i).2 = a' from hi]; simp)
            _ ≤ _ := by
                refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => hnn a y l
                obtain ⟨-, hl1, hl2⟩ := mem_filter.1 hl
                exact mem_filter.2 ⟨mem_univ _, fun i => ⟨fun h => (hl1 i).1 (mem_insert_of_mem h),
                  fun h => (hl1 i).2 (mem_insert_of_mem h)⟩, hl2⟩
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSX fun y _ _ => hnn' a y
  have hcard : k / 2 - X.card ≤ ((nbh A x \ X).card : ℝ) := by
    by_cases hV : ∃ w, w ≠ x ∧ w ∉ X
    · obtain ⟨w, hw, -⟩ := hV
      have h1 := H.row w {w} (mem_singleton_self w) (by rw [card_singleton]; omega) x hw.symm
      have h2 : ((nbh A x ∩ matched P w {w}).card : ℝ) ≤ (nbh A x).card := by
        exact_mod_cast card_le_card inter_subset_left
      have h3 : (nbh A x).card ≤ (nbh A x \ X).card + X.card := by
        have := le_card_sdiff X (nbh A x)
        omega
      have h4 : ((nbh A x).card : ℝ) ≤ (nbh A x \ X).card + X.card := by exact_mod_cast h3
      linarith
    · exfalso
      push Not at hV
      have h1 := H.all x X hx (by omega)
      have h2 : matched P x X = ∅ := by
        refine eq_empty_of_forall_notMem fun w hw => ?_
        obtain ⟨v, hv⟩ := mem_matched.1 hw
        have h3 := (link_ne_zero.1 hv).2.1
        exact h3 (hV w fun h => h3 (h ▸ hx))
      rw [h2, card_empty] at h1
      have h3 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
      norm_num at h1
      linarith
  calc _ ≤ ((nbh A x \ X).card : ℝ) * (k / 2 * (Λ / 2) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _a ∈ nbh A x \ X, k / 2 * (Λ / 2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum key
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun a ha => mem_compl.2 (mem_sdiff.1 ha).2) fun a _ _ =>
        sum_nonneg fun y _ => hnn' a y

/-- **Reverse configurations of the block comparison.** -/
lemma block_up {X : Finset V} {x b c : V} (hx : x ∈ X) (hX : X.card + 2 * m + 8 ≤ b₀) :
    ∑ a ∈ Xᶜ, ∑ y ∈ (insert a X)ᶜ, sumInj (insert y (insert a X)) (fun l : Links V (m + 1) =>
        ∑ J ∈ interiors (insert y (insert a X) ∪ (ofLinks l c).points) (m + 1),
          ind F P (toggle x b a (ofLinks l c).rev) * ind F P (toggle y a b J)) ≤
      adj (freeLeave F P) x b * adj (freeLeave F P) b c *
        (Fintype.card V * (2 * k) * ((2 * Λ') * (2 * Λ))) := by
  classical
  have hΛ := H.L0
  have hΛ' := H.L0'
  set A := freeLeave F P with hA
  have h1 : ∀ a y, sumInj (insert y (insert a X)) (fun l : Links V (m + 1) =>
      ∑ J ∈ interiors (insert y (insert a X) ∪ (ofLinks l c).points) (m + 1),
        ind F P (toggle x b a (ofLinks l c).rev) * ind F P (toggle y a b J)) ≤
      adj A x b * adj A b c * adj A a y * ((2 * Λ') * (2 * Λ)) := by
    intro a y
    set Y := insert y (insert a X) with hY
    have hYc : Y.card ≤ X.card + 2 := by
      refine (card_insert_le _ _).trans ?_
      have := card_insert_le a X
      omega
    have hxY : x ∈ Y := by simp [hY, hx]
    calc _ ≤ sumInj Y fun l : Links V (m + 1) =>
          ind F P (toggle x b a (ofLinks l c).rev) * (adj A y a * (2 * Λ)) := by
          refine sum_le_sum fun l _ => ?_
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left (H.toggles_le (by simp [hY]) ?_) (ind_nonneg _ _ _)
          have h2 := card_union_le Y (ofLinks l c).points
          have h3 := (ofLinks l c).card_points_le
          omega
      _ = (∑ z ∈ Yᶜ, ∑ I ∈ interiors (insert z Y) m, ind F P (toggle x b a (consInterior c z I))) *
            (adj A y a * (2 * Λ)) := by
          rw [← sumInj_reverse Y c fun I => ind F P (toggle x b a I)]
          exact (sum_mul _ _ _).symm
      _ ≤ (adj A x b * adj A b c * (2 * Λ')) * (adj A y a * (2 * Λ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (adj_nonneg _ _ _) (by linarith))
          simp only [toggle_consInterior, ind_union, ind_pair_eq, ind_block_eq]
          calc _ = ∑ z ∈ Yᶜ, adj A x b * adj A b c * blk P x c z * pathCount F P m (insert z Y) x z a :=
                sum_congr rfl fun z _ => by rw [pathCount, mul_sum]
            _ ≤ ∑ z ∈ Yᶜ, adj A x b * adj A b c * blk P x c z * (2 * Λ') := by
                refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_
                  (mul_nonneg (mul_nonneg (adj_nonneg _ _ _) (adj_nonneg _ _ _)) (blk_nonneg _ _ _))
                refine H.path_le' (mem_insert_of_mem hxY) ?_ fun h => mem_compl.1 hz (h ▸ hxY)
                have := card_insert_le z Y
                omega
            _ = adj A x b * adj A b c * (2 * Λ') * ∑ z ∈ Yᶜ, blk P x c z := by
                rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
            _ ≤ adj A x b * adj A b c * (2 * Λ') * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (adj_nonneg _ _ _)
                  (adj_nonneg _ _ _)) (by linarith))
                exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
                  blk_nonneg _ _ _).trans (sum_blk_le H.packing x c)
            _ = _ := mul_one _
      _ = _ := by rw [adj_symm A y a]; ring
  have hc0 : 0 ≤ adj A x b * adj A b c := mul_nonneg (adj_nonneg _ _ _) (adj_nonneg _ _ _)
  have hnn : ∀ a y, 0 ≤ adj A x b * adj A b c * adj A a y * ((2 * Λ') * (2 * Λ)) := fun a y =>
    mul_nonneg (mul_nonneg hc0 (adj_nonneg _ _ _)) (by positivity)
  calc _ ≤ ∑ a, ∑ y, adj A x b * adj A b c * adj A a y * ((2 * Λ') * (2 * Λ)) := by
        refine (sum_le_sum fun a _ => (sum_le_sum fun y _ => h1 a y).trans
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hnn a y)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => sum_nonneg fun y _ => hnn a y
    _ = adj A x b * adj A b c * ((∑ a, ∑ y, adj A a y) * ((2 * Λ') * (2 * Λ))) := by
        simp only [← sum_mul, ← mul_sum]; ring
    _ ≤ adj A x b * adj A b c * ((∑ _a : V, 2 * k) * ((2 * Λ') * (2 * Λ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hc0
        exact sum_le_sum fun a _ => H.deg a
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end Counts

end Toggles

end StsV4.Host

namespace StsV4.Host
open Finset StsV4.Local StsV4.Local.Prescription StsV4.Local.Interior

/-! ### The crude bound -/

section Crude

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {𝒬 : Finset (Finset (Finset V))}
  {k Λ Λ' ν : ℝ} {m b₀ B₂ : ℕ}

lemma sum4_comm {α β γ δ π : Type} (s : Finset α) (t : α → Finset β) (u : α → β → Finset γ)
    (v : α → β → γ → Finset δ) (𝒬 : Finset π) (g : π → α → β → γ → δ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ∑ e ∈ v a b c, ∑ P ∈ 𝒬, g P a b c e =
      ∑ P ∈ 𝒬, ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ∑ e ∈ v a b c, g P a b c e :=
  (sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => sum_comm).trans
    sum_comm).trans sum_comm).trans sum_comm

/-- Double counting of configurations: a lower bound for the forward configurations and an upper bound
for the reverse configurations in every packing, and an exchange up to the error `ν`. -/
lemma double_count {α β γ δ : Type} (h𝒬 : 𝒬.Nonempty) (s : Finset α) (t : α → Finset β)
    (u : α → β → Finset γ) (v : α → β → γ → Finset δ) (T T' : α → β → γ → δ → Prescription V)
    (S S' : Prescription V) {lo up M : ℝ} (hν : 0 ≤ ν)
    (hsw : ∀ a ∈ s, ∀ b ∈ t a, ∀ c ∈ u a b, ∀ e ∈ v a b c,
      prob F 𝒬 (T a b c e) ≤ prob F 𝒬 (T' a b c e) + ν)
    (hlo : ∀ P ∈ 𝒬, ind F P S * lo ≤ ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ∑ e ∈ v a b c,
      ind F P (T a b c e))
    (hup : ∀ P ∈ 𝒬, ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ∑ e ∈ v a b c, ind F P (T' a b c e) ≤
      ind F P S' * up)
    (hM : ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ((v a b c).card : ℝ) ≤ M) :
    prob F 𝒬 S * lo ≤ prob F 𝒬 S' * up + M * ν := by
  have hc : (0 : ℝ) < 𝒬.card := by exact_mod_cast h𝒬.card_pos
  have h1 : ∀ T : α → β → γ → δ → Prescription V,
      ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ∑ e ∈ v a b c, prob F 𝒬 (T a b c e) =
      (∑ P ∈ 𝒬, ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ∑ e ∈ v a b c, ind F P (T a b c e)) / 𝒬.card := by
    intro T
    simp only [prob, ← sum_div]
    rw [sum4_comm]
  calc prob F 𝒬 S * lo = (∑ P ∈ 𝒬, ind F P S * lo) / 𝒬.card := by
        rw [prob, ← sum_mul]; ring
    _ ≤ (∑ P ∈ 𝒬, ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ∑ e ∈ v a b c, ind F P (T a b c e)) / 𝒬.card :=
        div_le_div_of_nonneg_right (sum_le_sum hlo) hc.le
    _ = ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ∑ e ∈ v a b c, prob F 𝒬 (T a b c e) := (h1 T).symm
    _ ≤ ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ∑ e ∈ v a b c, (prob F 𝒬 (T' a b c e) + ν) :=
        sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc => sum_le_sum fun e he =>
          hsw a ha b hb c hc e he
    _ = ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ∑ e ∈ v a b c, prob F 𝒬 (T' a b c e) +
          (∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ((v a b c).card : ℝ)) * ν := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_mul]
    _ ≤ (∑ P ∈ 𝒬, ind F P S' * up) / 𝒬.card + M * ν := by
        rw [h1 T']
        exact add_le_add (div_le_div_of_nonneg_right (sum_le_sum hup) hc.le)
          (mul_le_mul_of_nonneg_right hM hν)
    _ = _ := by rw [prob, ← sum_mul]; ring

/-- The assumptions on the family `𝒬` of the packings that pass the tests. -/
structure Family (F : SimpleGraph V) (𝒬 : Finset (Finset (Finset V))) (k Λ Λ' ν : ℝ)
    (m b₀ B₂ : ℕ) : Prop where
  nonempty : 𝒬.Nonempty
  sub : ∀ P ∈ 𝒬, IsPacking P ∧ F ≤ leaveGraph P
  counts : ∀ P ∈ 𝒬, Counts F P k m b₀ Λ Λ'
  nu0 : 0 ≤ ν
  /-- exchanges change the probabilities only by the smoothing error -/
  swap : ∀ T T', SwapEquiv T T' → T.size ≤ B₂ → |prob F 𝒬 T - prob F 𝒬 T'| ≤ ν

lemma Family.zero (H : Family F 𝒬 k Λ Λ' ν m b₀ B₂) {S : Prescription V} (h : ¬Compatible F S) :
    prob F 𝒬 S = 0 := by
  rw [prob, sum_eq_zero, zero_div]
  intro P hP
  exact ind_of_not_holds fun h2 => h (h2.compatible (H.sub P hP).1 (H.sub P hP).2)

lemma card_links (n : ℕ) : (Fintype.card (Links V n) : ℝ) = (Fintype.card V : ℝ) ^ (2 * n) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul]; push_cast; rfl

/-- The number of configurations. -/
lemma config_card {γ : Type} (hN : (1 : ℝ) ≤ Fintype.card V) (s : Finset V) (t : V → Finset V)
    (u : V → V → Finset γ) (Y : V → V → γ → Finset V) (n : ℕ)
    (hu : ∀ a b, ((u a b).card : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 * n + 1)) :
    ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ((interiors (Y a b c) n).card : ℝ) ≤
      (Fintype.card V : ℝ) ^ (4 * n + 4) := by
  have h1 : ∀ s : Finset V, (s.card : ℝ) ≤ Fintype.card V := fun s => by exact_mod_cast card_le_univ s
  set N := (Fintype.card V : ℝ) with hNd
  calc _ ≤ ∑ a ∈ s, ∑ b ∈ t a, N ^ (2 * n + 1) * N ^ (2 * n + 1) := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        refine (sum_le_sum fun c _ => card_interiors_le (Y a b c)).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hu a b) (by positivity)
    _ ≤ ∑ _a ∈ s, N * (N ^ (2 * n + 1) * N ^ (2 * n + 1)) := by
        refine sum_le_sum fun a _ => ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (h1 _) (by positivity)
    _ ≤ N * (N * (N ^ (2 * n + 1) * N ^ (2 * n + 1))) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (h1 _) (by positivity)
    _ = _ := by ring

variable (H : Family F 𝒬 k Λ Λ' ν m b₀ B₂) (hN : (1 : ℝ) ≤ Fintype.card V) (hk : 0 ≤ k)
include H hN hk

/-- **The edge comparison** for the crude bound. -/
theorem crude_edge {S : Prescription V} {x a : V} (hS : Compatible F (S ∪ pair s(x, a)))
    (he : s(x, a) ∉ S.free) (hb : 3 * S.size + 2 + 2 * m + 8 ≤ b₀)
    (hB : S.size + 2 * (2 * (m + 1) + 3) ≤ B₂) :
    prob F 𝒬 (S ∪ pair s(x, a)) * (Fintype.card V / 2 * (k / 2 * (Λ / 2) ^ 2)) ≤
      prob F 𝒬 S * ((2 * k) ^ 2 * (2 * Λ) ^ 2) + (Fintype.card V : ℝ) ^ (4 * (m + 1) + 4) * ν := by
  have hxa : x ≠ a := fun h => hS.proper s(x, a) (by simp) (by simp [h])
  have hSp := hS.left.proper'
  set X := insert x (insert a S.points) with hX
  have hXc : X.card ≤ 3 * S.size + 2 := by
    have h1 : X.card ≤ _ := card_insert_le x (insert a S.points)
    have h2 := card_insert_le a S.points
    have h3 := card_points_le hSp
    omega
  have hSX : S.Within X := S.within_points.mono fun v hv => by simp [hX, hv]
  have hx : x ∈ X := by simp [hX]
  have ha : a ∈ X := by simp [hX]
  have hpa : s(x, a) ∉ S.pairs := fun h => by
    rcases Local.Prescription.mem_pairs.1 h with h | h
    · exact he h
    · refine Finset.disjoint_left.1 hS.disjoint (show s(x, a) ∈ (S ∪ pair s(x, a)).free by simp) ?_
      rw [blockPairs_union]; exact mem_union_left _ h
  refine double_count (F := F) H.nonempty Xᶜ (fun b => (insert b X)ᶜ)
    (fun b y => interiors (insert y (insert b X)) (m + 1))
    (fun b y I => interiors (insert y (insert b X) ∪ I.points) (m + 1))
    (fun b y I J => S ∪ toggle x a b I ∪ toggle y b a J)
    (fun b y I J => S ∪ toggle x b a I.rev ∪ toggle y a b J.rev) (S ∪ pair s(x, a)) S H.nu0
    ?_ ?_ ?_ (config_card hN _ _ _ _ _ fun b y => card_interiors_le _)
  · intro b hbX y hy I hI J hJ
    rw [mem_compl] at hbX hy
    have hsw := edge_comparison (X := insert b X) hSp (hSX.mono (subset_insert _ _))
      (mem_insert_of_mem hx) (mem_insert_of_mem ha) (mem_insert_self _ _) hxa
      (fun h => hbX (h ▸ hx)) (fun h => hbX (h ▸ ha)) hpa
      (fun h => hbX (hSX.mem_of_mem_pairs h (by simp))) hy hI hJ
    have h1 := H.swap _ _ hsw (by
      have h2 := size_union_le (S ∪ toggle x a b I) (toggle y b a J)
      have h3 := size_union_le S (toggle x a b I)
      have h4 := size_toggle_le x a b I
      have h5 := size_toggle_le y b a J
      omega)
    linarith [(abs_le.1 h1).2]
  · intro P hP
    by_cases h : Holds F P (S ∪ pair s(x, a))
    · obtain ⟨h1, h2⟩ := holds_union.1 h
      rw [ind_of_holds h, one_mul]
      simp only [ind_union, ind_of_holds h1, one_mul]
      exact (H.counts P hP).edge_low hx ha (holds_pair.1 h2) (by omega) hk
    · rw [ind_of_not_holds h, zero_mul]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        ind_nonneg _ _ _
  · intro P hP
    have h1 := (H.counts P hP).edge_up (a := a) hx (by omega : X.card + 2 * m + 8 ≤ b₀) hk
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (ind_nonneg F P S))
    simp only [mul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun y _ => ?_
    rw [← sum_interiors_rev]
    refine sum_congr rfl fun I _ => ?_
    rw [points_rev, ← sum_interiors_rev]
    refine sum_congr rfl fun J _ => ?_
    simp only [ind_union, rev_rev]
    ring

/-- **The block comparison** for the crude bound. -/
theorem crude_block {S : Prescription V} {x b c : V} (hS : Compatible F (S ∪ block {x, b, c}))
    (hbn : ({x, b, c} : Finset V) ∉ S.blocks) (hb : 3 * S.size + 3 + 2 * m + 8 ≤ b₀)
    (hB : S.size + 2 * (2 * (m + 1) + 3) ≤ B₂) :
    prob F 𝒬 (S ∪ block {x, b, c}) *
        ((k / 2 - (3 * S.size + 3 : ℕ)) * (k / 2 * (Λ / 2) ^ 2)) ≤
      prob F 𝒬 (S ∪ pair s(x, b) ∪ pair s(b, c)) *
        (Fintype.card V * (2 * k) * ((2 * Λ') * (2 * Λ))) +
        (Fintype.card V : ℝ) ^ (4 * (m + 1) + 4) * ν := by
  classical
  have hSp := hS.left.proper'
  obtain ⟨hxb, hxc, hbc⟩ := ne_of_card_triple (hS.packing.1 {x, b, c} (by simp))
  have hnew : ∀ u v, u ∈ ({x, b, c} : Finset V) → v ∈ ({x, b, c} : Finset V) → u ≠ v →
      s(u, v) ∉ S.pairs := by
    intro u v hu hv huv h
    rcases Local.Prescription.mem_pairs.1 h with h | h
    · refine Finset.disjoint_left.1 hS.disjoint
        (show s(u, v) ∈ (S ∪ block {x, b, c}).free by simp [h]) ?_
      exact mem_blockPairs.2 ⟨huv, {x, b, c}, by simp, hu, hv⟩
    · obtain ⟨-, b', hb', hu', hv'⟩ := mem_blockPairs.1 h
      exact hbn (hS.packing.2 u v huv b' (by simp [hb']) {x, b, c} (by simp) hu' hv' hu hv ▸ hb')
  set X := insert x (insert b (insert c S.points)) with hX
  have hXc : X.card ≤ 3 * S.size + 3 := by
    have h1 : X.card ≤ _ := card_insert_le x (insert b (insert c S.points))
    have h2 := card_insert_le b (insert c S.points)
    have h4 := card_insert_le c S.points
    have h3 := card_points_le hSp
    omega
  have hSX : S.Within X := S.within_points.mono fun v hv => by simp [hX, hv]
  have hx : x ∈ X := by simp [hX]
  have hbX : b ∈ X := by simp [hX]
  have hcX : c ∈ X := by simp [hX]
  refine double_count (F := F) H.nonempty Xᶜ (fun a => (insert a X)ᶜ)
    (fun a y => univ.filter fun l : Links V (m + 1) => Fresh (insert y (insert a X)) l ∧ IsInj l)
    (fun a y l => interiors (insert y (insert a X) ∪ (ofLinks l c).points) (m + 1))
    (fun a y l J => S ∪ toggle x a b (ofLinks l c) ∪ toggle y b a J)
    (fun a y l J => S ∪ toggle x b a (ofLinks l c).rev ∪ toggle y a b J.rev) (S ∪ block {x, b, c})
    (S ∪ pair s(x, b) ∪ pair s(b, c)) H.nu0 ?_ ?_ ?_ (config_card hN _ _ _ _ _ fun a y => ?_)
  · intro a haX y hy l hl J hJ
    rw [mem_compl] at haX hy
    obtain ⟨-, hl1, hl2⟩ := mem_filter.1 hl
    have hax : a ≠ x := fun h => haX (h ▸ hx)
    have hab : a ≠ b := fun h => haX (h ▸ hbX)
    have hac : a ≠ c := fun h => haX (h ▸ hcX)
    have hBB : BlockBase S (insert a X) x a b c := ⟨hSp, hSX.mono (subset_insert _ _),
      mem_insert_of_mem hx, mem_insert_self _ _, mem_insert_of_mem hbX, mem_insert_of_mem hcX, hax.symm,
      hxb, hab, hxc.symm, hac.symm, hbc.symm, fun h => haX (hSX.mem_of_mem_pairs h (by simp)),
      hnew x b (by simp) (by simp) hxb, hnew x c (by simp) (by simp) hxc,
      hnew b c (by simp) (by simp) hbc⟩
    have hcY : c ∈ insert y (insert a X) := by simp [hcX]
    have hI : ofLinks l c ∈ blockInteriors (insert y (insert a X)) c (m + 1) := by
      obtain ⟨h1, h2, h3⟩ := isInj_iff.1 hl2
      have e1 : ∀ i : Fin (m + 1), (ofLinks l c).1 i.castSucc = (l i).1 := fun i => stepR_castSucc c l i
      have e2 : (ofLinks l c).1 (Fin.last (m + 1)) = c := stepR_last c l
      refine mem_filter.2 ⟨mem_univ _, fun i j => ?_, h2, fun i j => ?_, e2,
        fun i => by rw [e1]; exact (hl1 i).1, fun i => (hl1 i).2⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
        · exact fun _ => rfl
        · rw [e1, e2]; exact fun h => absurd (h ▸ hcY) (hl1 j).1
        · rw [e1, e2]; exact fun h => absurd (h ▸ hcY) (hl1 i).1
        · rw [e1, e1]; exact fun h => by rw [h1 h]
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [e2]; exact fun h => (hl1 j).2 ((show c = (l j).2 from h) ▸ hcY)
        · rw [e1]; exact h3 i j
    have hsw := hBB.swapEquiv (Nat.succ_pos m) hy hI hJ
    have h1 := H.swap _ _ hsw (by
      have h2 := size_union_le (S ∪ toggle x a b (ofLinks l c)) (toggle y b a J)
      have h3 := size_union_le S (toggle x a b (ofLinks l c))
      have h4 := size_toggle_le x a b (ofLinks l c)
      have h5 := size_toggle_le y b a J
      omega)
    linarith [(abs_le.1 h1).2]
  · intro P hP
    by_cases h : Holds F P (S ∪ block {x, b, c})
    · obtain ⟨h1, h2⟩ := holds_union.1 h
      rw [ind_of_holds h, one_mul]
      simp only [ind_union, ind_of_holds h1, one_mul]
      have h3 := (H.counts P hP).block_low hx hbX hcX (holds_block.1 h2) (by omega) hk
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h3
      have : (X.card : ℝ) ≤ (3 * S.size + 3 : ℕ) := by exact_mod_cast hXc
      linarith
    · rw [ind_of_not_holds h, zero_mul]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        ind_nonneg _ _ _
  · intro P hP
    have h1 := (H.counts P hP).block_up (b := b) (c := c) hx (by omega : X.card + 2 * m + 8 ≤ b₀)
    have h2 := mul_le_mul_of_nonneg_left h1 (ind_nonneg F P S)
    have e1 : ind F P S * (adj (freeLeave F P) x b * adj (freeLeave F P) b c *
        (Fintype.card V * (2 * k) * ((2 * Λ') * (2 * Λ)))) =
        ind F P (S ∪ pair s(x, b) ∪ pair s(b, c)) *
          (Fintype.card V * (2 * k) * ((2 * Λ') * (2 * Λ))) := by
      rw [ind_union, ind_union, ind_pair_eq, ind_pair_eq]; ring
    rw [e1] at h2
    refine le_trans (le_of_eq ?_) h2
    simp only [mul_sum, sumInj]
    refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
    refine sum_congr (by congr!) fun l _ => ?_
    rw [← sum_interiors_rev]
    refine sum_congr rfl fun J _ => ?_
    simp only [ind_union, rev_rev]
    ring
  · refine le_trans ?_ (pow_le_pow_right₀ hN (Nat.le_succ (2 * (m + 1))))
    rw [← card_links]
    exact_mod_cast card_le_univ _

/-- **The crude bound** `ℙ(𝒮) = O(w(𝒮))`: remove first the blocks and then the free pairs. -/
theorem crude_bound {h : ℝ} {B : ℕ} (hh : 0 < h) (hkN : k ≤ Fintype.card V) (hkh : k ≤ 2 * h) (hhk : h ≤ 2 * k)
    (hkB : 4 * (6 * (B : ℝ) + 3) ≤ k) (hk6 : 6 ≤ k) (hΛ : 1 ≤ Λ) (hΛ' : k * Λ' = Λ)
    (hb : 6 * B + 3 + 2 * m + 8 ≤ b₀) (hB : 2 * B + 2 * (2 * (m + 1) + 3) ≤ B₂)
    (herr : ∀ S : Prescription V, S.size ≤ 2 * B →
      (Fintype.card V : ℝ) ^ (4 * (m + 1) + 4) * ν ≤ weight h S) :
    ∀ (β φ : ℕ) (S : Prescription V), S.blocks.card = β → S.free.card = φ → 2 * β + φ ≤ 2 * B →
      prob F 𝒬 S ≤ 1025 ^ (3 * β + φ) * weight h S := by
  have hN0 : (0 : ℝ) < Fintype.card V := by linarith
  have hk0 : 0 < k := by linarith
  set N := (Fintype.card V : ℝ) with hNd
  set E := N ^ (4 * (m + 1) + 4) * ν with hE
  have hE0 : 0 ≤ E := mul_nonneg (by positivity) H.nu0
  have hw : ∀ S : Prescription V, 0 ≤ weight h S := fun S => weight_nonneg hh.le S
  intro β
  induction β with
  | zero =>
    intro φ
    induction φ with
    | zero =>
      intro S h1 h2 _
      have h3 : S = ∅ := Prescription.ext (card_eq_zero.1 h1) (card_eq_zero.1 h2)
      rw [h3, prob_empty H.nonempty, weight_empty]; norm_num
    | succ φ ih =>
      intro S h1 h2 h3
      by_cases hc : Compatible F S
      swap
      · rw [H.zero hc]; exact mul_nonneg (by positivity) (hw S)
      obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < S.free.card)
      set S₀ : Prescription V := ⟨S.blocks, S.free.erase e⟩ with hS₀
      have hSe : S = S₀ ∪ pair e := by
        ext z
        · simp [hS₀]
        · simp only [hS₀, free_union, free_pair, mem_union, mem_erase, mem_singleton]
          constructor
          · intro hz; by_cases h : z = e
            · exact Or.inr h
            · exact Or.inl ⟨h, hz⟩
          · rintro (h | rfl)
            exacts [h.2, he]
      have hn : e ∉ S₀.free := by simp [hS₀]
      have hc0 : S₀.blocks.card = 0 := h1
      have hf0 : S₀.free.card = φ := by simp only [hS₀]; rw [card_erase_of_mem he, h2]; rfl
      have hih := ih S₀ hc0 hf0 (by omega)
      have hsz : S₀.size = φ := by rw [size, hc0, hf0, zero_add]
      have hstep : prob F 𝒬 (S₀ ∪ pair e) * (N / 2 * (k / 2 * (Λ / 2) ^ 2)) ≤
          prob F 𝒬 S₀ * ((2 * k) ^ 2 * (2 * Λ) ^ 2) + E := by
        rw [hSe] at hc
        revert hc hn
        induction e with | _ x a =>
        intro hc hn
        exact crude_edge H hN hk hc hn (by omega) (by omega)
      have hEw : E ≤ weight h S := herr S (by rw [size]; omega)
      rw [hSe] at hEw ⊢
      rw [weight_union_pair h hn] at hEw ⊢
      have hw0 := hw S₀
      have hd : N / 2 * (k / 2 * (Λ / 2) ^ 2) = N * k * Λ ^ 2 / 16 := by ring
      have hpos : 0 < N * k * Λ ^ 2 / 16 := by positivity
      rw [hd] at hstep
      refine le_of_mul_le_mul_right (hstep.trans ?_) hpos
      have hbig : 1 ≤ N * k * Λ ^ 2 / 16 := by
        have h5 : (6 : ℝ) * 6 ≤ N * k := by gcongr; linarith
        have h6 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
        nlinarith
      have h4 : prob F 𝒬 S₀ * ((2 * k) ^ 2 * (2 * Λ) ^ 2) ≤
          1025 ^ (3 * 0 + φ) * weight h S₀ * (512 * (h / N)) * (N * k * Λ ^ 2 / 16) := by
        calc _ ≤ 1025 ^ (3 * 0 + φ) * weight h S₀ * ((2 * k) ^ 2 * (2 * Λ) ^ 2) := by gcongr
          _ = 1025 ^ (3 * 0 + φ) * weight h S₀ * (256 * (k / N)) * (N * k * Λ ^ 2 / 16) := by
              field_simp; ring
          _ ≤ _ := by
              have : 256 * (k / N) ≤ 512 * (h / N) := by
                have : k / N ≤ 2 * h / N := by gcongr
                calc 256 * (k / N) ≤ 256 * (2 * h / N) := by linarith
                  _ = _ := by ring
              gcongr
      have h5 : E ≤ weight h S₀ * (h / N) * (N * k * Λ ^ 2 / 16) := by
        calc E ≤ weight h S₀ * (h / N) * 1 := by rw [mul_one]; exact hEw
          _ ≤ _ := by gcongr
      have h6 : (1 : ℝ) ≤ 1025 ^ (3 * 0 + φ) := one_le_pow₀ (by norm_num)
      have h7 : 0 ≤ weight h S₀ * (h / N) * (N * k * Λ ^ 2 / 16) := by positivity
      calc _ ≤ (1025 ^ (3 * 0 + φ) * 512 + 1) * (weight h S₀ * (h / N) * (N * k * Λ ^ 2 / 16)) := by
            linarith
        _ ≤ (1025 ^ (3 * 0 + (φ + 1))) * (weight h S₀ * (h / N) * (N * k * Λ ^ 2 / 16)) := by
            refine mul_le_mul_of_nonneg_right ?_ h7
            rw [← add_assoc, pow_succ]; linarith
        _ = _ := by ring
  | succ β ih =>
    intro φ S h1 h2 h3
    by_cases hc : Compatible F S
    swap
    · rw [H.zero hc]; exact mul_nonneg (by positivity) (hw S)
    obtain ⟨b, hb'⟩ := card_pos.1 (by omega : 0 < S.blocks.card)
    set S₀ : Prescription V := ⟨S.blocks.erase b, S.free⟩ with hS₀
    have hSe : S = S₀ ∪ block b := by
      ext z
      · simp only [hS₀, blocks_union, blocks_block, mem_union, mem_erase, mem_singleton]
        constructor
        · intro hz; by_cases h : z = b
          · exact Or.inr h
          · exact Or.inl ⟨h, hz⟩
        · rintro (h | rfl)
          exacts [h.2, hb']
      · simp [hS₀]
    have hn : b ∉ S₀.blocks := by simp [hS₀]
    have hc0 : S₀.blocks.card = β := by simp only [hS₀]; rw [card_erase_of_mem hb', h1]; rfl
    have hf0 : S₀.free.card = φ := h2
    have hsz : S₀.size = β + φ := by rw [size, hc0, hf0]
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 (hc.packing.1 b hb')
    have hEw : E ≤ weight h S := herr S (by rw [size]; omega)
    rw [hSe] at hc hEw ⊢
    have hstep := crude_block H hN hk hc hn (by omega) (by omega)
    -- the two new free pairs
    have hnew : ∀ u v, u ∈ ({x, y, z} : Finset V) → v ∈ ({x, y, z} : Finset V) → u ≠ v →
        s(u, v) ∉ S₀.free := by
      intro u v hu hv huv h
      refine Finset.disjoint_left.1 hc.disjoint
        (show s(u, v) ∈ (S₀ ∪ block {x, y, z}).free by simp [h]) ?_
      exact mem_blockPairs.2 ⟨huv, {x, y, z}, by simp, hu, hv⟩
    have hn1 : s(x, y) ∉ S₀.free := hnew x y (by simp) (by simp) hxy
    have hn2 : s(y, z) ∉ (S₀ ∪ pair s(x, y)).free := by
      simp only [free_union, free_pair, mem_union, mem_singleton, not_or]
      refine ⟨hnew y z (by simp) (by simp) hyz, fun h => ?_⟩
      rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨-, h5⟩
      exacts [hxy h5.symm, hxz h5.symm]
    set S₂ := S₀ ∪ pair s(x, y) ∪ pair s(y, z) with hS₂
    have hc2 : S₂.blocks.card = β := by simp [hS₂, hc0]
    have hf2 : S₂.free.card = φ + 2 := by
      rw [hS₂, free_union, free_pair, card_union_of_disjoint (disjoint_singleton_right.2 hn2),
        free_union, free_pair, card_union_of_disjoint (disjoint_singleton_right.2 hn1), hf0]
      simp
    have hih := ih (φ + 2) S₂ hc2 hf2 (by omega)
    rw [hS₂, weight_union_pair h hn2, weight_union_pair h hn1, ← hS₂] at hih
    rw [weight_union_block h hn] at hEw ⊢
    have hw0 := hw S₀
    have hlow : k / 4 ≤ k / 2 - (3 * S₀.size + 3 : ℕ) := by
      have h5 : ((3 * S₀.size + 3 : ℕ) : ℝ) ≤ 6 * B + 3 := by
        rw [hsz]; exact_mod_cast (by omega : 3 * (β + φ) + 3 ≤ 6 * B + 3)
      linarith
    have hp0 : 0 ≤ prob F 𝒬 (S₀ ∪ block {x, y, z}) := prob_nonneg _ _ _
    have hpos : 0 < k ^ 2 * Λ ^ 2 / 32 := by positivity
    have hstep' : prob F 𝒬 (S₀ ∪ block {x, y, z}) * (k ^ 2 * Λ ^ 2 / 32) ≤
        prob F 𝒬 S₂ * (8 * N * Λ ^ 2) + E := by
      calc _ = prob F 𝒬 (S₀ ∪ block {x, y, z}) * (k / 4 * (k / 2 * (Λ / 2) ^ 2)) := by ring
        _ ≤ prob F 𝒬 (S₀ ∪ block {x, y, z}) *
            ((k / 2 - (3 * S₀.size + 3 : ℕ)) * (k / 2 * (Λ / 2) ^ 2)) := by gcongr
        _ ≤ _ := hstep
        _ = prob F 𝒬 S₂ * (8 * N * (k * Λ') * Λ) + E := by rw [hE]; ring
        _ = _ := by rw [hΛ']; ring
    refine le_of_mul_le_mul_right (hstep'.trans ?_) hpos
    have hbig : 1 ≤ k ^ 2 * Λ ^ 2 / 32 := by
      have h6 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
      have h5 : (6 : ℝ) ^ 2 ≤ k ^ 2 := by gcongr
      nlinarith
    set K : ℝ := 1025 ^ (3 * β + (φ + 2)) with hK
    have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
    have h4 : prob F 𝒬 S₂ * (8 * N * Λ ^ 2) ≤ K * 1024 * (weight h S₀ * N⁻¹ * (k ^ 2 * Λ ^ 2 / 32)) := by
      calc _ ≤ K * (weight h S₀ * (h / N) * (h / N)) * (8 * N * Λ ^ 2) := by gcongr
        _ = K * (weight h S₀ * N⁻¹ * (8 * h ^ 2 * Λ ^ 2)) := by field_simp
        _ ≤ K * (weight h S₀ * N⁻¹ * (8 * (2 * k) ^ 2 * Λ ^ 2)) := by gcongr
        _ = _ := by ring
    have h5 : E ≤ weight h S₀ * N⁻¹ * (k ^ 2 * Λ ^ 2 / 32) := by
      calc E ≤ weight h S₀ * N⁻¹ * 1 := by rw [mul_one]; exact hEw
        _ ≤ _ := by gcongr
    have h7 : 0 ≤ weight h S₀ * N⁻¹ * (k ^ 2 * Λ ^ 2 / 32) := by positivity
    calc _ ≤ (K * 1024 + 1) * (weight h S₀ * N⁻¹ * (k ^ 2 * Λ ^ 2 / 32)) := by linarith
      _ ≤ (K * 1025) * (weight h S₀ * N⁻¹ * (k ^ 2 * Λ ^ 2 / 32)) := by
          refine mul_le_mul_of_nonneg_right ?_ h7
          linarith
      _ = _ := by rw [hK, ← pow_succ, show 3 * β + (φ + 2) + 1 = 3 * (β + 1) + φ by ring]; ring

end Crude

end StsV4.Host

namespace StsV4.Host
open Finset StsV4.Local StsV4.Local.Prescription
open scoped Matrix.Norms.L2Operator

/-! ### Proposition 7.4 -/

section Mean

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ} {k R : ℕ} {t c a : ℝ}

/-- The mean degree is `k + O(1)`. -/
lemma mean_close (hN : (0 : ℝ) < Fintype.card V) (hS : Setting c k F d) : |meanDeg d - k| ≤ c := by
  have h1 : meanDeg d - k = (∑ v, ((d v : ℝ) - k)) / Fintype.card V := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, meanDeg, degSum]; field_simp
  rw [h1, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  calc _ ≤ ∑ v, |(d v : ℝ) - k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : V, c := sum_le_sum fun v _ => hS.deg v
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- **The operator norm on the tests:** `‖A / h - J / N‖ = O(k^{-1/10} log N)`. -/
lemma norm_centred (hs : Scale R t k (Fintype.card V)) (hS : Setting c k F d) (hc : 1 ≤ c)
    (hck : 2 * c ≤ k) (ha : 0 < a) (hlog : 32 * (a + c) * Real.log (2 * Fintype.card V) ≤ t)
    {P : Finset (Finset V)} (hT : Tests k a (nbh F) (freeLeave F P)) :
    ‖centredMatrix (meanDeg d) F P‖ ≤ 1 / t := by
  have hN := hs.N_pos
  have hk := hs.k_pos
  have ht := hs.pos
  have hm := abs_le.1 (mean_close hN hS)
  set h := meanDeg d with hh
  have hh2 : (k : ℝ) / 2 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hK : 0 < 2 * (a + c) / t ^ 2 := by positivity
  refine (norm_of_rect _ hK fun S T => ?_).trans ?_
  · have h1 := hT.rect S T
    rw [hs.rpow_rect] at h1
    set r := √((S.card : ℝ) * T.card) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hST : (S.card : ℝ) * T.card ≤ Fintype.card V * r := by
      have f1 : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
      have f2 : (T.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ T
      have f3 : r ≤ Fintype.card V := by
        refine Real.sqrt_le_iff.2 ⟨hN.le, ?_⟩
        rw [sq]; gcongr
      calc (S.card : ℝ) * T.card = r * r := (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ _ := by gcongr
    have e1 : ∑ i ∈ S, ∑ j ∈ T, centredMatrix h F P i j =
        h⁻¹ * (edgesIn (freeLeave F P) S T - k / Fintype.card V * (S.card * T.card)) +
          (k - h) / h * ((S.card * T.card) / Fintype.card V) := by
      simp only [centredMatrix, freeMatrix_eq, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
        edgesIn]
      field_simp
      ring
    rw [e1]
    have g1 : |h⁻¹ * (edgesIn (freeLeave F P) S T - k / Fintype.card V * (S.card * T.card))| ≤
        2 * a / t ^ 2 * r := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hh0), inv_mul_le_iff₀ hh0]
      refine h1.trans ?_
      calc a * t ^ 18 * r = t ^ 20 / 2 * (2 * a / t ^ 2 * r) := by field_simp
        _ ≤ h * (2 * a / t ^ 2 * r) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hs.pow]; exact hh2
    have g2 : |(k - h) / h * ((S.card * T.card) / Fintype.card V)| ≤ 2 * c / t ^ 2 * r := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (S.card : ℝ) * T.card / Fintype.card V)]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · rw [abs_div, abs_of_pos hh0, div_le_div_iff₀ hh0 (by positivity)]
        have h3 : |(k : ℝ) - h| ≤ c := by rw [abs_sub_comm]; exact abs_le.2 hm
        have h4 : t ^ 2 ≤ k := by
          rw [← hs.pow]; exact pow_le_pow_right₀ hs.one_le (by norm_num)
        calc |(k : ℝ) - h| * t ^ 2 ≤ c * k := by gcongr
          _ = 2 * c * (k / 2) := by ring
          _ ≤ 2 * c * h := by gcongr
      · rw [div_le_iff₀ hN, mul_comm r]; exact hST
    calc _ ≤ 2 * a / t ^ 2 * r + 2 * c / t ^ 2 * r := (abs_add_le _ _).trans (add_le_add g1 g2)
      _ = _ := by ring
  · have hl0 : 0 ≤ Real.log (2 * Fintype.card V) := by
      refine Real.log_nonneg ?_
      linarith [hs.one_le_k.trans hs.k_le_N]
    calc 8 * (2 * (a + c) / t ^ 2) * Real.log (2 * Fintype.card V) =
          (16 * (a + c) * Real.log (2 * Fintype.card V)) / t ^ 2 := by ring
      _ ≤ t / t ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ (a + c) * Real.log (2 * Fintype.card V) := by positivity
          linarith
      _ = 1 / t := by field_simp

/-- `M(𝒮)` has the order of `w(𝒮)` for compatible prescriptions. -/
lemma mainTerm_ge {S : Prescription V} {B : ℕ} (hS : Compatible F S) (hB : S.size ≤ B)
    (hh : 1 ≤ meanDeg d) (hd : ∀ v, meanDeg d / 2 + B ≤ d v) :
    weight (meanDeg d) S ≤ 4 ^ B * mainTerm F d S := by
  set h := meanDeg d with hhd
  have hN := Pinning.card_pos_of hh
  have hD := Pinning.degSum_eq hh
  rw [← hhd] at hD
  have hh0 : 0 < h := by linarith
  have h1 : ∀ v, (h / 2) ^ S.fdeg v ≤ ((d v).descFactorial (S.fdeg v) : ℝ) := by
    intro v
    have hf : S.fdeg v ≤ B := (card_filter_le _ _).trans ((Nat.le_add_left _ _).trans hB)
    have hf' : (S.fdeg v : ℝ) ≤ B := by exact_mod_cast hf
    have h2 : S.fdeg v ≤ d v + 1 := by
      have : (S.fdeg v : ℝ) ≤ d v := by linarith [hd v]
      have h3 : S.fdeg v ≤ d v := by exact_mod_cast this
      omega
    have h3 := Nat.pow_sub_le_descFactorial (d v) (S.fdeg v)
    have h4 : ((d v + 1 - S.fdeg v : ℕ) : ℝ) ^ S.fdeg v ≤ (d v).descFactorial (S.fdeg v) := by
      exact_mod_cast h3
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) h4
    rw [Nat.cast_sub h2]; push_cast
    linarith [hd v]
  have h2 : (h / 2) ^ (2 * S.free.card) ≤ ∏ v, ((d v).descFactorial (S.fdeg v) : ℝ) := by
    rw [← sum_fdeg hS.proper, ← prod_pow_eq_pow_sum]
    gcongr with v _
    exact h1 v
  have hf : S.free.card ≤ B := (Nat.le_add_left _ _).trans hB
  rw [mainTerm_of_compatible hS, weight, hD]
  calc _ = 4 ^ S.free.card * (((Fintype.card V : ℝ)⁻¹) ^ S.blocks.card *
        ((Fintype.card V * h)⁻¹) ^ S.free.card * (h / 2) ^ (2 * S.free.card)) := by
        rw [pow_mul]
        have : (h / (Fintype.card V : ℝ)) ^ S.free.card =
            4 ^ S.free.card * (((Fintype.card V * h)⁻¹) ^ S.free.card * ((h / 2) ^ 2) ^ S.free.card) := by
          rw [← mul_pow, ← mul_pow]; congr 1; field_simp; norm_num
        rw [this]; ring
    _ ≤ 4 ^ B * (((Fintype.card V : ℝ)⁻¹) ^ S.blocks.card *
        ((Fintype.card V * h)⁻¹) ^ S.free.card * ∏ v, ((d v).descFactorial (S.fdeg v) : ℝ)) := by
        have h5 : (4 : ℝ) ^ S.free.card ≤ 4 ^ B := pow_le_pow_right₀ (by norm_num) hf
        gcongr

end Mean

section Main

/-- The counts of toggles hold for all packings that pass the tests. -/
theorem counts_scale {a c : ℝ} (hc : 1 ≤ c) (ha : 0 < a) (R b₀ : ℕ) {m : ℕ} (hm : minLinks R ≤ m) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {t : ℝ} {F : SimpleGraph V}
      {d : V → ℕ} {P : Finset (Finset V)}, Scale R t k (Fintype.card V) → T ≤ t → Setting c k F d →
      P ∈ host F d → Tests k a (nbh F) (freeLeave F P) →
      Counts F P k m b₀ ((k : ℝ) ^ (m + 1 + 1) / Fintype.card V)
        ((k : ℝ) ^ (m + 1) / Fintype.card V) := by
  obtain ⟨T₁, hT₁, h1⟩ := chain_count_scale (R := R) (B := b₀) hc ha hm
  obtain ⟨T₂, hT₂, h2⟩ := chain_count_scale (R := R) (B := b₀) (m := m + 1) hc ha (Nat.le_succ_of_le hm)
  refine ⟨max T₁ (max T₂ (max (2 * chainErr a c b₀ m) (max (2 * chainErr a c b₀ (m + 1))
    (2 * (c + 2 * b₀ + 2 * a) + 2 * (2 * b₀ + 1 + 2 * c))))), hT₁.trans (le_max_left _ _), ?_⟩
  intro V _ _ k t F d P hs hTt hS hP hT
  simp only [max_le_iff] at hTt
  obtain ⟨g1, g2, g3, g4, g5⟩ := hTt
  have ht := hs.pos
  have h1t := hs.one_le
  have hN := hs.N_pos
  have hk := hs.k_pos
  have ht6 : t ≤ t ^ 6 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 6 := pow_le_pow_right₀ h1t (by norm_num)
  have htk : t ≤ k := by
    rw [← hs.pow]
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 20 := pow_le_pow_right₀ h1t (by norm_num)
  have hb0 : (0 : ℝ) ≤ b₀ := Nat.cast_nonneg _
  have e1 : chainErr a c b₀ m / t ^ 6 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have e2 : chainErr a c b₀ (m + 1) / t ^ 6 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hckk : c ≤ k := by linarith
  have L0 : 0 ≤ (k : ℝ) ^ (m + 1) / Fintype.card V := by positivity
  have L1 : 0 ≤ (k : ℝ) ^ (m + 1 + 1) / Fintype.card V := by positivity
  refine ⟨(mem_host.1 hP).1, L1, L0, fun u => ?_, fun x X hx hX u v hu hv => ?_,
    fun x X hx hX u v hu hv => ?_, fun x X hx hX u v hu hv => ?_, fun x X hx hX => ?_,
    fun x X hx hX u hu => ?_⟩
  · rw [sum_adj_univ, card_nbh_free hP]; linarith [(abs_le.1 (hS.deg u)).2]
  · have h3 := (abs_le.1 (h2 hs g2 hS hP hT hx hX u v hu hv)).2
    have h4 := mul_le_mul_of_nonneg_right e2 L1
    unfold chains
    linarith
  · have h3 := (abs_le.1 (h2 hs g2 hS hP hT hx hX u v hu hv)).1
    have h4 := mul_le_mul_of_nonneg_right e2 L1
    unfold chains
    linarith
  · have h3 := (abs_le.1 (h1 hs g1 hS hP hT hx hX u v hu hv)).2
    have h4 := mul_le_mul_of_nonneg_right e1 L0
    unfold chains
    linarith
  · have h3 := card_matched hS hP hx
    have hX' : (X.card : ℝ) ≤ b₀ := by exact_mod_cast hX
    have h4 : 2 * (2 * b₀ + 1 + 2 * c) * k ≤ Fintype.card V := by
      refine le_trans ?_ hs.k_mul_le
      rw [mul_comm (k : ℝ)]
      refine mul_le_mul_of_nonneg_right ?_ hk.le
      calc 2 * (2 * b₀ + 1 + 2 * c) ≤ t ^ 1 := by rw [pow_one]; linarith
        _ ≤ t ^ 80 := pow_le_pow_right₀ h1t (by norm_num)
    have h5 : 2 * (X.card : ℝ) + (k + c) + c * k ≤ (2 * b₀ + 1 + 2 * c) * k := by
      have := hs.one_le_k
      nlinarith
    linarith
  · have h3 := (abs_le.1 (row_matched hs hS hP hT hx hu)).1
    have hX' : (X.card : ℝ) ≤ b₀ := by exact_mod_cast hX
    have h4 : ∑ v : matched P x X, freeMatrix F P u v =
        ((nbh (freeLeave F P) u ∩ matched P x X).card : ℝ) := by
      rw [sum_coe_sort (matched P x X) fun v => freeMatrix F P u v, ← sum_adj]
      exact sum_congr rfl fun v _ => freeMatrix_eq F P u v
    rw [h4] at h3
    have h5 : c + 2 * X.card + 2 * a * t ^ 14 ≤ k / 2 := by
      have h6 : (1 : ℝ) ≤ t ^ 14 := one_le_pow₀ h1t
      calc c + 2 * (X.card : ℝ) + 2 * a * t ^ 14 ≤ (c + 2 * b₀) * 1 + 2 * a * t ^ 14 := by linarith
        _ ≤ (c + 2 * b₀) * t ^ 14 + 2 * a * t ^ 14 := by gcongr
        _ = (c + 2 * b₀ + 2 * a) * t ^ 14 := by ring
        _ ≤ t / 2 * t ^ 14 := by gcongr; linarith
        _ = t ^ 15 / 2 := by ring
        _ ≤ t ^ 20 / 2 := by
            have := pow_le_pow_right₀ h1t (by norm_num : 15 ≤ 20)
            linarith
        _ = _ := by rw [hs.pow]
    linarith

/-- Weights are bounded below by a power of `1 / N`. -/
lemma weight_ge {V : Type} [Fintype V] [DecidableEq V] {h : ℝ} (hN : (1 : ℝ) ≤ Fintype.card V)
    (hh : 1 ≤ h) {S : Prescription V} (s : ℕ) (hs : S.size ≤ s) :
    ((Fintype.card V : ℝ) ^ s)⁻¹ ≤ weight h S := by
  have hN0 : (0 : ℝ) < Fintype.card V := by linarith
  rw [weight]
  calc ((Fintype.card V : ℝ) ^ s)⁻¹ ≤ ((Fintype.card V : ℝ) ^ S.size)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ hN hs)
    _ = (1 / (Fintype.card V : ℝ)) ^ S.free.card * (Fintype.card V : ℝ)⁻¹ ^ S.blocks.card := by
        rw [size, pow_add, one_div, inv_pow, inv_pow, mul_inv, mul_comm]
    _ ≤ _ := by gcongr

/-- **A bounded number of changes** leads from `𝒢_{a/2}(F)` to `𝒢_a(F)`. -/
lemma goodHost_stable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
    {k R z : ℕ} {t a : ℝ} (hs : Scale R t k (Fintype.card V)) (ha : 0 < a)
    (hz : 2 * (4 * (z : ℝ)) / a ≤ t) : ∀ P ∈ goodHost k (a / 2) F d, ∀ P' ∈ host F d,
      (∃ E : Finset (Sym2 V), E.card ≤ 2 * z ∧ ∀ u v, s(u, v) ∉ E →
        ((freeLeave F P').Adj u v ↔ (freeLeave F P).Adj u v)) → P' ∈ goodHost k a F d := by
  rintro P hP P' hP' ⟨E, hE, hE'⟩
  refine mem_goodHost.2 ⟨hP', ?_⟩
  have h1 := Tests.perturb hs (mem_goodHost.1 hP).2 (change_card hE') (δ := a / 2) (by
    have h2 : (E.card : ℝ) ≤ 2 * z := by exact_mod_cast hE
    rw [div_le_iff₀ ha] at hz
    have h3 : t ≤ t ^ 14 := by
      calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 14 := pow_le_pow_right₀ hs.one_le (by norm_num)
    have h4 : t * a ≤ t ^ 14 * a := by gcongr
    linarith)
  rwa [add_halves] at h1

/-- **The crude bound** `ℙ(𝒮) = O(w(𝒮))` under the uniform law on the packings in `Ω(F, d)` whose free
leave is in `𝒢_a(F)`, in terms of `t = k^{1/20}`. The inputs are Lemma 7.2 (through `counts_scale`),
Lemma 7.3 (through `smoothing_scale`) and the paired toggles of `Local/Toggles`. -/
theorem crude_scale {a c : ℝ} (ha : 0 < a) (hc : 1 ≤ c) (R B : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {t : ℝ} {F : SimpleGraph V}
      {d : V → ℕ}, Scale R t k (Fintype.card V) → T ≤ t → Setting c k F d →
      (goodHost k a F d).Nonempty → ∀ S : Prescription V, S.size ≤ B →
        prob F (goodHost k a F d) S ≤ 1025 ^ (6 * B) * weight (meanDeg d) S := by
  set m := minLinks R with hm
  set b₀ := 6 * B + 3 + 2 * m + 8 with hb₀
  set B₂ := 2 * B + 2 * (2 * (m + 1) + 3) with hB₂
  set Q := 4 * (m + 1) + 4 + 2 * B + 1 with hQ
  obtain ⟨T₁, hT₁, hcounts⟩ := counts_scale hc ha R b₀ (m := m) le_rfl
  obtain ⟨T₂, hT₂, hsmooth⟩ := smoothing_scale (a := a / 2) (a' := a) (by positivity) ha hc R Q
  refine ⟨max T₁ (max T₂ (max (4 * c + 4) (max (4 * (6 * (B : ℝ) + 3))
    (max (2 * (4 * (B₂ : ℝ)) / a) 6)))), hT₁.trans (le_max_left _ _), ?_⟩
  intro V _ _ k t F d hs hTt hS hne S hSB
  simp only [max_le_iff] at hTt
  obtain ⟨g1, g2, g4, g5, g6, g7⟩ := hTt
  have ht := hs.pos
  have h1t := hs.one_le
  have hN := hs.N_pos
  have hk := hs.k_pos
  have hkN := hs.k_le_N
  have hN1 : (1 : ℝ) ≤ Fintype.card V := hs.one_le_k.trans hkN
  have htk : t ≤ k := by
    rw [← hs.pow]
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 20 := pow_le_pow_right₀ h1t (by norm_num)
  have hmean := abs_le.1 (mean_close hN hS)
  set N := (Fintype.card V : ℝ) with hNd
  set h := meanDeg d with hh
  have hkh : (k : ℝ) ≤ 2 * h := by linarith
  have hhk : h ≤ 2 * k := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  set 𝒬 := goodHost k a F d with h𝒬
  set 𝒬' := goodHost k (a / 2) F d with h𝒬'
  have hsub : 𝒬' ⊆ 𝒬 := goodHost_mono (by linarith) F d
  have hQ0 : (0 : ℝ) < 𝒬.card := by exact_mod_cast hne.card_pos
  set ν := ((𝒬.card : ℝ) - 𝒬'.card) / 𝒬.card with hν
  have hν0 : 0 ≤ ν := by
    refine div_nonneg ?_ hQ0.le
    have : (𝒬'.card : ℝ) ≤ 𝒬.card := by exact_mod_cast card_le_card hsub
    linarith
  have hνQ : ν ≤ (N ^ Q)⁻¹ := by
    rw [hν, div_le_iff₀ hQ0]; exact hsmooth hs g2 hS
  have hfam : Family F 𝒬 k ((k : ℝ) ^ (m + 1 + 1) / N) ((k : ℝ) ^ (m + 1) / N) ν m b₀ B₂ := by
    refine ⟨hne, fun P hP => ?_, fun P hP => ?_, hν0, fun T T' hE hTB => ?_⟩
    · obtain ⟨h1, h2, -⟩ := mem_host.1 (goodHost_subset hP); exact ⟨h1, h2⟩
    · exact hcounts hs g1 hS (goodHost_subset hP) (mem_goodHost.1 hP).2
    · have hmap : ∀ T T' : Prescription V, SwapEquiv T T' → T.size ≤ B₂ → ∀ P ∈ 𝒬', Holds F P T →
          swapBlocks T T' P ∈ 𝒬 := by
        intro T T' hE hTB P hP hPT
        have hPh := goodHost_subset (hsub hP)
        obtain ⟨h1, h2, -⟩ := mem_host.1 hPh
        refine goodHost_stable hs ha g6 P hP _ (swap_mem_host hE hPh hPT).1
          ⟨T.free ∪ T'.free, ?_, fun u v huv => ?_⟩
        · have h3 := card_union_le T.free T'.free
          rw [← hE.free_eq] at h3
          rw [size] at hTB
          omega
        · rw [mem_union, not_or] at huv
          rw [freeLeave_swap_adj_iff hE h1 hPT ((hE.compatible_iff F).1 (hPT.compatible h1 h2))]
          simp [huv.1, huv.2]
      exact hE.prob_approx goodHost_subset hsub (hmap T T' hE hTB)
        (hmap T' T hE.symm (hE.size_eq ▸ hTB))
  have hΛ : 1 ≤ (k : ℝ) ^ (m + 1 + 1) / N := by
    rw [one_le_div hN, ← hs.pow, ← pow_mul]
    refine hs.hi.trans (pow_le_pow_right₀ h1t ?_)
    rw [hm, minLinks]; omega
  have h1 := crude_bound hfam hN1 hk.le hh0 hkN hkh hhk (B := B) (by linarith) (by linarith) hΛ
    (by rw [pow_succ (k : ℝ) (m + 1)]; ring) le_rfl le_rfl (fun S hS' => by
      refine le_trans ?_ (weight_ge hN1 hh1 (2 * B) hS')
      have hNQ : N ^ Q = N ^ (4 * (m + 1) + 4) * N ^ (2 * B) * N := by
        rw [hQ, pow_succ, pow_add N (4 * (m + 1) + 4) (2 * B)]
      calc N ^ (4 * (m + 1) + 4) * ν ≤ N ^ (4 * (m + 1) + 4) * (N ^ Q)⁻¹ := by gcongr
        _ = (N ^ (2 * B))⁻¹ * N⁻¹ := by rw [hNQ]; field_simp
        _ ≤ (N ^ (2 * B))⁻¹ * 1 := by gcongr; exact inv_le_one_of_one_le₀ hN1
        _ = _ := mul_one _) S.blocks.card S.free.card S rfl rfl (by rw [size] at hSB; omega)
  exact h1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by rw [size] at hSB; omega)) (weight_nonneg hh0.le S))

/-- The error of the local law is `O(k / N)`; this is the constant. -/
noncomputable def lawConst (R B : ℕ) (c : ℝ) : ℝ :=
  2 * Pinning.hostConst (40 * R + 5) B (20 * R)
    (2 * c + 1025 ^ (6 * (B + 20 * R * (4 * (40 * R + 5) + 10)))) * 4 ^ B

/-- **Proposition 7.4** in terms of `t = k^{1/20}`. For every compatible prescription of bounded size
`ℙ(𝒮) = (1 + O(k / N)) M(𝒮)` under the uniform law on the packings in `Ω(F, d)` whose free leave is in
`𝒢_a(F)`. -/
theorem local_law_scale {a c : ℝ} (ha : 0 < a) (hc : 1 ≤ c) (R B : ℕ) (hR : 1 ≤ R) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {t : ℝ} {F : SimpleGraph V}
      {d : V → ℕ}, Scale R t k (Fintype.card V) → T ≤ t → Setting c k F d →
      (goodHost k a F d).Nonempty → ∀ S : Prescription V, S.size ≤ B →
        |prob F (goodHost k a F d) S - mainTerm F d S| ≤
          lawConst R B c * (k / Fintype.card V) * mainTerm F d S := by
  -- the sizes
  set i := 20 * R with hi
  set M := 40 * R + 5 with hM
  set B₁ := B + i * (4 * M + 10) with hB₁
  set Q := B₁ + 1 with hQ
  set c' : ℝ := 2 * c + 1025 ^ (6 * B₁) with hc'
  have hpow1 : (1 : ℝ) ≤ 1025 ^ (6 * B₁) := one_le_pow₀ (by norm_num)
  have hc'1 : 1 ≤ c' := by linarith
  obtain ⟨T₁, hT₁, hcrude₀⟩ := crude_scale ha hc R B₁
  obtain ⟨T₂, hT₂, hsmooth⟩ := smoothing_scale (a := a / 2) (a' := a) (by positivity) ha hc R Q
  obtain ⟨T₃, hT₃, hlog⟩ := log_le_scale (32 * (a + c)) R
  refine ⟨max T₁ (max T₂ (max T₃ (max (4 * c + 4 * B + 4)
    (max (2 * (4 * (B₁ : ℝ)) / a) 6)))), hT₁.trans (le_max_left _ _), ?_⟩
  intro V _ _ k t F d hs hTt hS hne S hSB
  simp only [max_le_iff] at hTt
  obtain ⟨g1, g2, g3, g4, g6, g7⟩ := hTt
  have ht := hs.pos
  have h1t := hs.one_le
  have hN := hs.N_pos
  have hk := hs.k_pos
  have hkN := hs.k_le_N
  have hN1 : (1 : ℝ) ≤ Fintype.card V := hs.one_le_k.trans hkN
  have htk : t ≤ k := by
    rw [← hs.pow]
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 20 := pow_le_pow_right₀ h1t (by norm_num)
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hmean := abs_le.1 (mean_close hN hS)
  set N := (Fintype.card V : ℝ) with hNd
  set h := meanDeg d with hh
  have hkh : (k : ℝ) ≤ 2 * h := by linarith
  have hhk : h ≤ 2 * k := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hN2 : (2 : ℝ) * k ≤ N := by
    refine le_trans ?_ hs.k_mul_le
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    calc (2 : ℝ) ≤ t ^ 1 := by rw [pow_one]; linarith
      _ ≤ t ^ 80 := pow_le_pow_right₀ h1t (by norm_num)
  have hhN : h ≤ N := by linarith
  set 𝒬 := goodHost k a F d with h𝒬
  set 𝒬' := goodHost k (a / 2) F d with h𝒬'
  have hsub : 𝒬' ⊆ 𝒬 := goodHost_mono (by linarith) F d
  have hQ0 : (0 : ℝ) < 𝒬.card := by exact_mod_cast hne.card_pos
  set ν := ((𝒬.card : ℝ) - 𝒬'.card) / 𝒬.card with hν
  have hνQ : ν ≤ (N ^ Q)⁻¹ := by
    rw [hν, div_le_iff₀ hQ0]; exact hsmooth hs g2 hS
  have hcrude : ∀ S : Prescription V, S.size ≤ B₁ → prob F 𝒬 S ≤ c' * weight h S := by
    intro S hSB
    refine (hcrude₀ hs g1 hS hne S hSB).trans
      (mul_le_mul_of_nonneg_right ?_ (weight_nonneg hh0.le S))
    linarith
  -- the parameters of the iteration
  have htε : ∀ e : ℕ, 20 * R ≤ e → (1 / t) ^ e ≤ 2 * k / N := by
    intro e he
    rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, one_le_div hN]
    calc N ≤ t ^ (20 * R) := hs.hi
      _ ≤ t ^ e := pow_le_pow_right₀ h1t he
      _ ≤ 2 * k * t ^ e := le_mul_of_one_le_left (by positivity) (by linarith [hs.one_le_k])
  have ht1 : 1 / t ≤ 1 := by rw [div_le_one ht]; exact h1t
  have ht0 : 0 ≤ 1 / t := by positivity
  have hε0 : 0 ≤ 2 * (k : ℝ) / N := by positivity
  have hεle : ∀ x : ℝ, x ≤ 2 * k / N → x ≤ c' * (2 * k / N) := fun x hx =>
    hx.trans (le_mul_of_one_le_left hε0 hc'1)
  have hlaw := Pinning.host_local_law (F := F) (d := d) (m := M) (B := B) (i := i) (c := c')
    (θ := 1 / t) (η := 1 / t) (ε := 2 * k / N) (τ := 1 / t) (𝒬 := 𝒬) (𝒬' := 𝒬') (by omega) hc'1 hh1
    hhN ht0 le_rfl ht1 ?_ ?_ ?_ ?_ ?_ ?_ (htε i le_rfl) goodHost_subset hne hsub ?_ ?_ hcrude ht0 ht1
    ?_ ?_ hSB
  · -- the conclusion
    by_cases hcomp : Compatible F S
    · have hge := mainTerm_ge (d := d) hcomp hSB hh1 (fun v => by
        have h1 := (abs_le.1 (hS.deg v)).1
        rw [← hh]
        linarith)
      refine hlaw.trans ?_
      have hconst : 0 ≤ Pinning.hostConst M B i c' := by
        by_contra hcon
        push Not at hcon
        have h1 := (abs_nonneg _).trans hlaw
        have h2 : 0 < weight h S * (2 * k / N) := by
          have := weight_ge hN1 hh1 B hSB
          have h3 : 0 < (N ^ B)⁻¹ := by positivity
          have : 0 < weight h S := lt_of_lt_of_le h3 this
          positivity
        linarith [mul_neg_of_neg_of_pos hcon h2]
      calc _ ≤ Pinning.hostConst M B i c' * ((4 ^ B * mainTerm F d S) * (2 * k / N)) := by
            gcongr
        _ = _ := by rw [lawConst, hc', hB₁]; ring
    · rw [prob_of_not_compatible goodHost_subset hcomp, mainTerm_of_not_compatible hcomp]; simp
  · rw [one_div, inv_pow]
    refine inv_anti₀ (by positivity) ?_
    calc t ^ 4 ≤ t ^ 20 / 2 := by
          rw [le_div_iff₀ (by norm_num)]
          calc t ^ 4 * 2 ≤ t ^ 4 * t ^ 1 := by rw [pow_one]; gcongr; linarith
            _ = t ^ 5 := by ring
            _ ≤ _ := pow_le_pow_right₀ h1t (by norm_num)
      _ ≤ h := by rw [hs.pow]; linarith
  · exact div_le_div_of_nonneg_right hhk hN.le
  · rw [div_le_div_iff₀ hN ht, one_mul]
    calc 2 * k * t = k * (2 * t) := by ring
      _ ≤ k * (t * t) := by gcongr; linarith
      _ = k * t ^ 2 := by ring
      _ ≤ k * t ^ 80 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t (by norm_num)) hk.le
      _ ≤ N := hs.k_mul_le
  · intro v
    have h1 := abs_le.1 (hS.deg v)
    have h2 : |(d v : ℝ) - h| ≤ 2 * c := by rw [abs_le]; constructor <;> linarith
    refine h2.trans ?_
    have h3 : 1 ≤ 1 / t * h := by
      rw [one_div, inv_mul_eq_div, one_le_div ht]
      have h4 : 2 * t ≤ k := by
        rw [← hs.pow]
        calc 2 * t ≤ t * t := by gcongr; linarith
          _ = t ^ 2 := by ring
          _ ≤ _ := pow_le_pow_right₀ h1t (by norm_num)
      linarith
    calc 2 * c ≤ c' * 1 := by linarith
      _ ≤ c' * (1 / t * h) := by gcongr
      _ = _ := by ring
  · intro v
    refine (hS.forb v).trans ?_
    calc c * k ≤ c' * (2 * k) := by nlinarith
      _ = _ := by rw [mul_assoc, div_mul_cancel₀ _ hN.ne']
  · exact hεle _ (htε _ (by omega))
  · exact goodHost_stable hs ha g6
  · intro S hSB'
    refine hνQ.trans ?_
    have h1 := weight_ge hN1 hh1 B₁ hSB'
    have hw0 := weight_nonneg hh0.le S
    have h2 : (N ^ Q)⁻¹ ≤ (N ^ B₁)⁻¹ * N⁻¹ := by
      rw [← mul_inv, ← pow_succ]
    have h3 : N⁻¹ ≤ 2 * k / N := by
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_left (by positivity) (by linarith [hs.one_le_k])
    calc _ ≤ (N ^ B₁)⁻¹ * N⁻¹ := h2
      _ ≤ weight h S * (2 * k / N) := by gcongr
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hc'1
  · intro P hP
    exact norm_centred hs hS hc (by linarith) ha (hlog t k _ hs g3) (mem_goodHost.1 hP).2
  · refine hεle _ ?_
    rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hN]
    calc N * N ≤ t ^ (20 * R) * t ^ (20 * R) := mul_le_mul hs.hi hs.hi hN.le (by positivity)
      _ = t ^ (40 * R) := by rw [← pow_add]; congr 1; ring
      _ ≤ t ^ M := pow_le_pow_right₀ h1t (by omega)
      _ ≤ 2 * k * t ^ M := le_mul_of_one_le_left (by positivity) (by linarith [hs.one_le_k])

end Main

end StsV4.Host

namespace StsV4.Host

open Finset StsV4.Local StsV4.Local.Prescription

/-! ### The results in the range `k ≍ N^κ` -/

/-- **The crude bound** of Section 7.4: `ℙ(𝒮) = O(w(𝒮))` for prescriptions of bounded size, under the
uniform law on the packings in `Ω(F, d)` whose free leave is in `𝒢_a(F)`. -/
theorem crude_host {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (ha : 0 < a) (B : ℕ) :
    ∃ (C : ℝ) (N₀ : ℕ), ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ), Range κ c k (Fintype.card V) → Setting c k F d →
      0 < Z k a F d → ∀ S : Prescription V, S.size ≤ B →
        prob F (goodHost k a F d) S ≤ C * weight (meanDeg d) S := by
  obtain ⟨T, hT, h⟩ := crude_scale ha hc (expo κ) B
  obtain ⟨N₀, hN₀⟩ := Range.scale hκ hκ1 hc T
  refine ⟨1025 ^ (6 * B), N₀, fun {V} _ _ hN k F d hR hS hZ S hSB => ?_⟩
  obtain ⟨hs, hTt⟩ := hN₀ k _ hN hR
  exact h hs hTt hS (card_pos.1 hZ) S hSB

/-- **Proposition 7.4** (restricted local law for a fixed host). Let `0 < κ ≤ 1/200` and `k ≍ N^κ`, and
assume (7.1). Let `a > 0` be fixed and `Z_a(F, d) > 0`. Then under the uniform law on the packings in
`Ω(F, d)` whose free leave is in `𝒢_a(F)`, every prescription `𝒮` of bounded size satisfies
`ℙ(𝒮) = (1 + O(k / N)) M(𝒮)`. Here `M` is the main term of (7.2), which is `0` for incompatible
prescriptions. The constants do not depend on `F` and `d`. -/
theorem proposition_7_4 {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (ha : 0 < a)
    (B : ℕ) : ∃ (C : ℝ) (N₀ : ℕ), ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ), Range κ c k (Fintype.card V) → Setting c k F d →
      0 < Z k a F d → ∀ S : Prescription V, S.size ≤ B →
        |prob F (goodHost k a F d) S - mainTerm F d S| ≤
          C * (k / Fintype.card V) * mainTerm F d S := by
  obtain ⟨T, hT, h⟩ := local_law_scale ha hc (expo κ) B (one_le_expo hκ)
  obtain ⟨N₀, hN₀⟩ := Range.scale hκ hκ1 hc T
  refine ⟨lawConst (expo κ) B c, N₀, fun {V} _ _ hN k F d hR hS hZ S hSB => ?_⟩
  obtain ⟨hs, hTt⟩ := hN₀ k _ hN hR
  exact h hs hTt hS (card_pos.1 hZ) S hSB

end StsV4.Host

end
