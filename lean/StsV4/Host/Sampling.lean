module

public import StsV4.Host.Deletion
public import StsV4.Prob.Finite

/-!
# Random samples are admissible and good

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Lemma 7.10 of *The Asymptotic Number of Steiner Triple Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760).

Points are sampled independently and uniformly from `V`, with replacement; `Pr` is the probability of an
event for such a sample `x : ι → V`. All bounds hold for every fixed packing.
* `pr_multi`: if the coordinates in `J` have at most `m` admissible values each, given the other coordinates,
  the probability is at most `(m / N)^{|J|}`.
* `tr_moment`: **the trace moments** `𝔼 tr X^{2q} ≤ N (2q)^{2q} k^q` for the sum `X` of the centred matchings of
  `k` sampled points; `norm_tail`: the tail of `‖X‖`.
* `fixed_tail`, `wit_tail`: intersections of a row with fixed sets, and of two moving rows.
* `lemma_7_10`: **Lemma 7.10**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Host

open Finset StsV4.Local
open scoped Matrix.Norms.L2Operator

/-! ### Independent samples -/

section Sample

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

open Classical in
/-- The probability of an event for a uniformly random function `x : ι → V`. -/
noncomputable def Pr (E : (ι → V) → Prop) : ℝ :=
  ((univ.filter E).card : ℝ) / Fintype.card (ι → V)

lemma pr_nonneg (E : (ι → V) → Prop) : 0 ≤ Pr E := by unfold Pr; positivity

lemma pr_mono {E E' : (ι → V) → Prop} (h : ∀ x, E x → E' x) : Pr E ≤ Pr E' := by
  classical
  unfold Pr
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, h x (mem_filter.1 hx).2⟩

/-- The union bound. -/
lemma pr_exists {α : Type} (s : Finset α) (E : α → (ι → V) → Prop) {b : ℝ} (hb : ∀ a ∈ s, Pr (E a) ≤ b) :
    Pr (fun x => ∃ a ∈ s, E a x) ≤ s.card * b := by
  classical
  have h1 : (univ.filter fun x : ι → V => ∃ a ∈ s, E a x) ⊆ s.biUnion fun a => univ.filter (E a) := by
    intro x hx
    obtain ⟨a, ha, h⟩ := (mem_filter.1 hx).2
    exact mem_biUnion.2 ⟨a, ha, mem_filter.2 ⟨mem_univ _, h⟩⟩
  have h2 : ((univ.filter fun x : ι → V => ∃ a ∈ s, E a x).card : ℝ) ≤
      ∑ a ∈ s, ((univ.filter (E a)).card : ℝ) := by
    exact_mod_cast (card_le_card h1).trans card_biUnion_le
  calc Pr (fun x => ∃ a ∈ s, E a x) ≤ ∑ a ∈ s, Pr (E a) := by
        unfold Pr
        rw [← sum_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        convert h2
    _ ≤ ∑ _a ∈ s, b := sum_le_sum hb
    _ = _ := by rw [sum_const, nsmul_eq_mul]

lemma pr_or (E E' : (ι → V) → Prop) : Pr (fun x => E x ∨ E' x) ≤ Pr E + Pr E' := by
  classical
  unfold Pr
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have : (univ.filter fun x : ι → V => E x ∨ E' x) ⊆ univ.filter E ∪ univ.filter E' := by
    intro x hx
    rw [mem_union, mem_filter, mem_filter]
    rcases (mem_filter.1 hx).2 with h | h
    · exact Or.inl ⟨mem_univ _, h⟩
    · exact Or.inr ⟨mem_univ _, h⟩
  have h2 := (card_le_card this).trans (card_union_le _ _)
  have h3 := (Nat.cast_le (α := ℝ)).2 h2
  rw [Nat.cast_add] at h3
  convert h3

/-- **Conditioning.** Let every coordinate `j ∈ J` be restricted to a set of at most `m` values that depends
only on the coordinates outside `J`. This has probability at most `(m / N)^{|J|}`. -/
theorem pr_multi [Nonempty V] (J : Finset ι) (S : ι → (ι → V) → Finset V) (m : ℕ)
    (hS : ∀ j ∈ J, ∀ x x', (∀ i ∉ J, x i = x' i) → S j x = S j x') (hm : ∀ j ∈ J, ∀ x, (S j x).card ≤ m) :
    Pr (fun x => ∀ j ∈ J, x j ∈ S j x) ≤ ((m : ℝ) / Fintype.card V) ^ J.card := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ J) fun _ : ι => V
  let z₀ : {i // i ∈ J} → V := fun _ => Classical.arbitrary V
  have hout : ∀ z y, ∀ i (hi : i ∉ J), e.symm (z, y) i = y ⟨i, hi⟩ := fun z y i hi => by
    simp [e, Equiv.piEquivPiSubtypeProd, hi]
  have hin : ∀ z y, ∀ i (hi : i ∈ J), e.symm (z, y) i = z ⟨i, hi⟩ := fun z y i hi => by
    simp [e, Equiv.piEquivPiSubtypeProd, hi]
  have h1 : (univ.filter fun x : ι → V => ∀ j ∈ J, x j ∈ S j x).card ≤
      ∑ _y : {i // i ∉ J} → V, m ^ J.card := by
    calc _ = (univ.filter fun p : ({i // i ∈ J} → V) × ({i // i ∉ J} → V) =>
          ∀ j : {i // i ∈ J}, p.1 j ∈ S j (e.symm (z₀, p.2))).card := by
          refine card_bij (fun x _ => e x) (fun x hx => ?_) (fun x _ x' _ h => e.injective h) fun p hp => ?_
          · refine mem_filter.2 ⟨mem_univ _, fun j => ?_⟩
            have h2 := (mem_filter.1 hx).2 j j.2
            rw [hS j j.2 (e.symm (z₀, (e x).2)) x fun i hi => by rw [hout _ _ i hi]; rfl]
            exact h2
          · refine ⟨e.symm p, mem_filter.2 ⟨mem_univ _, fun j hj => ?_⟩, e.apply_symm_apply p⟩
            have h2 := (mem_filter.1 hp).2 ⟨j, hj⟩
            rw [hS j hj (e.symm p) (e.symm (z₀, p.2)) fun i hi => by
              rw [show e.symm p = e.symm (p.1, p.2) from rfl, hout _ _ i hi, hout _ _ i hi]]
            rw [show e.symm p = e.symm (p.1, p.2) from rfl, hin _ _ j hj]
            exact h2
      _ = ∑ y : {i // i ∉ J} → V, (univ.filter fun z : {i // i ∈ J} → V =>
          ∀ j : {i // i ∈ J}, z j ∈ S j (e.symm (z₀, y))).card := by
          rw [card_filter, Fintype.sum_prod_type_right]
          exact sum_congr rfl fun y _ => (card_filter _ _).symm
      _ ≤ _ := by
          refine sum_le_sum fun y _ => ?_
          have h2 : (univ.filter fun z : {i // i ∈ J} → V =>
              ∀ j : {i // i ∈ J}, z j ∈ S j (e.symm (z₀, y))) =
              Fintype.piFinset fun j : {i // i ∈ J} => S j (e.symm (z₀, y)) := by
            ext z; simp [Fintype.mem_piFinset]
          rw [h2, Fintype.card_piFinset]
          calc _ ≤ ∏ _j : {i // i ∈ J}, m := prod_le_prod fun j _ => hm j j.2 _
            _ = _ := by rw [prod_const, card_univ, Fintype.card_coe]
  have h3 : Fintype.card (ι → V) = Fintype.card V ^ J.card * Fintype.card ({i // i ∉ J} → V) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe]
  have hc : (0 : ℝ) < Fintype.card ({i // i ∉ J} → V) := by exact_mod_cast Fintype.card_pos
  unfold Pr
  rw [h3, div_pow]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : ((univ.filter fun x : ι → V => ∀ j ∈ J, x j ∈ S j x).card : ℝ) ≤
      Fintype.card ({i // i ∉ J} → V) * (m : ℝ) ^ J.card := by
    rw [sum_const, card_univ, smul_eq_mul] at h1
    exact_mod_cast h1
  calc _ ≤ Fintype.card ({i // i ∉ J} → V) * (m : ℝ) ^ J.card * (Fintype.card V : ℝ) ^ J.card := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        convert h4
    _ = _ := by ring

/-- One coordinate with at most `m` values, given the others. -/
lemma pr_one [Nonempty V] (a : ι) (S : (ι → V) → Finset V) (m : ℕ) {E : (ι → V) → Prop}
    (hS : ∀ x x', (∀ i, i ≠ a → x i = x' i) → S x = S x') (hm : ∀ x, (S x).card ≤ m)
    (hE : ∀ x, E x → x a ∈ S x) : Pr E ≤ (m : ℝ) / Fintype.card V := by
  have h1 := pr_multi {a} (fun _ => S) m (fun j hj x x' h => hS x x' fun i hi => h i (by simpa using hi))
    fun _ _ => hm
  rw [card_singleton, pow_one] at h1
  refine (pr_mono fun x hx j hj => ?_).trans h1
  rw [mem_singleton.1 hj]; exact hE x hx

/-- Sums over functions, one coordinate at a time. -/
lemma sum_eq_zero_of_coord [Nonempty V] (a : ι) (f : (ι → V) → ℝ)
    (h : ∀ x, ∑ b, f (Function.update x a b) = 0) : ∑ x, f x = 0 := by
  rw [← (Equiv.funSplitAt a V).symm.sum_comp, Fintype.sum_prod_type_right]
  refine sum_eq_zero fun y _ => ?_
  rw [← h ((Equiv.funSplitAt a V).symm (Classical.arbitrary V, y))]
  refine sum_congr rfl fun b _ => congrArg f ?_
  funext i
  by_cases hi : i = a
  · subst hi; simp [Equiv.funSplitAt, Equiv.piSplitAt]
  · simp [Equiv.funSplitAt, Equiv.piSplitAt, hi]

end Sample

/-! ### Trace moments -/

section Trace

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Words in which every letter occurs at least twice. -/
lemma card_words {k q : ℕ} (hq : 1 ≤ q) : ((univ.filter fun w : Fin (2 * q) → Fin k =>
    ∀ l, ∃ l', l' ≠ l ∧ w l' = w l).card) ≤ k ^ q * q ^ (2 * q) := by
  classical
  have hsub : (univ.filter fun w : Fin (2 * q) → Fin k => ∀ l, ∃ l', l' ≠ l ∧ w l' = w l) ⊆
      (univ : Finset ((Fin q → Fin k) × (Fin (2 * q) → Fin q))).image fun p => p.1 ∘ p.2 := by
    intro w hw
    have h1 := (mem_filter.1 hw).2
    have h2 : (univ.image w).card ≤ q := by
      have h3 : (univ.image w).card * 2 ≤ (univ : Finset (Fin (2 * q))).card := by
        rw [card_eq_sum_card_image w univ, ← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun b hb => ?_
        obtain ⟨l, -, rfl⟩ := mem_image.1 hb
        obtain ⟨l', hl, hl'⟩ := h1 l
        have h4 : ({l', l} : Finset (Fin (2 * q))) ⊆ univ.filter fun a => w a = w l := by
          intro a ha
          rcases mem_insert.1 ha with rfl | ha
          · exact mem_filter.2 ⟨mem_univ _, hl'⟩
          · rw [mem_singleton.1 ha]; exact mem_filter.2 ⟨mem_univ _, rfl⟩
        have h5 := card_le_card h4
        rwa [card_pair hl] at h5
      rw [card_univ, Fintype.card_fin] at h3
      omega
    -- enumerate the letters
    obtain ⟨v, hv⟩ : ∃ v : Fin q → Fin k, ∀ l, ∃ i, v i = w l := by
      have l₀ : Fin (2 * q) := ⟨0, by omega⟩
      let e := (univ.image w).equivFin
      refine ⟨fun i => if h : (i : ℕ) < (univ.image w).card then (e.symm ⟨i, h⟩ : Fin k) else w l₀,
        fun l => ?_⟩
      set i := e ⟨w l, mem_image_of_mem w (mem_univ l)⟩ with hi
      refine ⟨⟨i, i.2.trans_le h2⟩, ?_⟩
      simp [hi]
    choose σ hσ using hv
    exact mem_image.2 ⟨(v, σ), mem_univ _, funext fun l => hσ l⟩
  refine (card_le_card hsub).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]

/-- The matching at `r` as a matrix. -/
abbrev Qm (P : Finset (Finset V)) (r : V) : Matrix V V ℝ := linkMatrix P r ∅

lemma Qm_apply (P : Finset (Finset V)) (r u v : V) :
    Qm P r u v = if ({r, u, v} : Finset V) ∈ P then 1 else 0 := by simp [Qm, linkMatrix]

/-- The mean of the matching matrices. -/
noncomputable def Qmean (P : Finset (Finset V)) : Matrix V V ℝ := (Fintype.card V : ℝ)⁻¹ • ∑ r, Qm P r

/-- The centred matching matrix. -/
noncomputable def Ym (P : Finset (Finset V)) (r : V) : Matrix V V ℝ := Qm P r - Qmean P

variable {P : Finset (Finset V)}

lemma Qm_norm (hP : IsPacking P) (r : V) : ‖Qm P r‖ ≤ 1 := by
  refine Kernel.Words.op_of_unit zero_le_one fun a b ha hb => ?_
  have h0 : ∀ i j, 0 ≤ Qm P r i j := fun i j => link_nonneg i j
  have h1 : ∀ i, ∑ j, Qm P r i j ≤ 1 := fun i => sum_link_le_one hP i
  have h2 : ∀ j, ∑ i, Qm P r i j ≤ 1 := fun j => by
    simp only [Qm, linkMatrix_symm P r ∅ _ j]; exact sum_link_le_one hP j
  calc _ ≤ ∑ i, ∑ j, Qm P r i j * ((a i ^ 2 + b j ^ 2) / 2) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun j _ => ?_))
        have e : a i * Qm P r i j * b j = Qm P r i j * (a i * b j) := by ring
        rw [e, abs_mul, abs_of_nonneg (h0 i j)]
        refine mul_le_mul_of_nonneg_left ?_ (h0 i j)
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a i + b j), sq_nonneg (a i - b j)]
    _ = (∑ i, a i ^ 2 * ∑ j, Qm P r i j) / 2 + (∑ j, b j ^ 2 * ∑ i, Qm P r i j) / 2 := by
        have e1 : ∑ j, b j ^ 2 * ∑ i, Qm P r i j = ∑ i, ∑ j, b j ^ 2 * Qm P r i j := by
          simp only [mul_sum]; exact sum_comm
        rw [e1, sum_div, sum_div, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, sum_div, sum_div, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ (∑ i, a i ^ 2 * 1) / 2 + (∑ j, b j ^ 2 * 1) / 2 := by
        gcongr with i _ j _
        · exact h1 i
        · exact h2 j
    _ = 1 := by simp only [mul_one, ha, hb]; norm_num

lemma Ym_norm [Nonempty V] (hP : IsPacking P) (r : V) : ‖Ym P r‖ ≤ 2 := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 : ‖Qmean P‖ ≤ 1 := by
    rw [Qmean, norm_smul, norm_inv, Real.norm_of_nonneg hN.le, inv_mul_le_iff₀ hN, mul_one]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun r _ => Qm_norm hP r).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact (norm_sub_le _ _).trans (by linarith [Qm_norm hP r])

lemma sum_Ym [Nonempty V] (P : Finset (Finset V)) : ∑ r, Ym P r = 0 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Ym, sum_sub_distrib, sum_const, card_univ]
  rw [Qmean, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN, one_smul, sub_self]

lemma Ym_symm (P : Finset (Finset V)) (r : V) : (Ym P r).transpose = Ym P r := by
  ext u v
  simp only [Matrix.transpose_apply, Ym, Qmean, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    Qm, linkMatrix_symm P _ ∅ v u]

lemma norm_prod_ofFn {n : ℕ} (f : Fin (n + 1) → Matrix V V ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i, ‖f i‖ ≤ c) :
    ‖(List.ofFn f).prod‖ ≤ c ^ (n + 1) := by
  induction n with
  | zero => simpa using hf 0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, pow_succ']
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hf 0) (ih _ fun i => hf _) (norm_nonneg _) hc)

lemma abs_trace_le (M : Matrix V V ℝ) : |M.trace| ≤ Fintype.card V * ‖M‖ := by
  rw [Matrix.trace]
  have h1 : ∀ i ∈ (univ : Finset V), |M.diag i| ≤ ‖M‖ := fun i _ => by
    have := Matrix.norm_apply_le_l2_opNorm M i i
    rwa [Real.norm_eq_abs] at this
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sum of the centred matchings at the sampled points of a group; `β` lists the positions. -/
noncomputable def Xm (P : Finset (Finset V)) {k : ℕ} (β : Fin k → ι) (x : ι → V) : Matrix V V ℝ :=
  ∑ j, Ym P (x (β j))

/-- **The trace moments.** `𝔼 tr X^{2q} ≤ N 2^{2q} q^{2q} k^q`. Only words in which every index occurs at least
twice contribute. -/
theorem tr_moment [Nonempty V] (hP : IsPacking P) {k q : ℕ} (hq : 1 ≤ q) {β : Fin k → ι}
    (hβ : Function.Injective β) : ∑ x : ι → V, (Xm P β x ^ (2 * q)).trace ≤
      Fintype.card (ι → V) * (Fintype.card V * 2 ^ (2 * q) * (k ^ q * q ^ (2 * q) : ℕ)) := by
  classical
  let f := MultilinearMap.mkPiAlgebraFin ℝ (2 * q) (Matrix V V ℝ)
  have h1 : ∀ x : ι → V, Xm P β x ^ (2 * q) = ∑ w : Fin (2 * q) → Fin k, f fun l => Ym P (x (β (w l))) := by
    intro x
    rw [← MultilinearMap.mkPiAlgebraFin_apply_const (R := ℝ), Xm]
    exact MultilinearMap.map_sum f fun _ j => Ym P (x (β j))
  have h2 : ∑ x : ι → V, (Xm P β x ^ (2 * q)).trace =
      ∑ w : Fin (2 * q) → Fin k, ∑ x : ι → V, (f fun l => Ym P (x (β (w l)))).trace := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [h1, Matrix.trace_sum]
  -- words with a single index vanish
  have h3 : ∀ w : Fin (2 * q) → Fin k, (¬∀ l, ∃ l', l' ≠ l ∧ w l' = w l) →
      ∑ x : ι → V, (f fun l => Ym P (x (β (w l)))).trace = 0 := by
    intro w hw
    push Not at hw
    obtain ⟨l, hl⟩ := hw
    refine sum_eq_zero_of_coord (β (w l)) _ fun x => ?_
    have h4 : ∀ b, (fun l' => Ym P (Function.update x (β (w l)) b (β (w l')))) =
        Function.update (fun l' => Ym P (x (β (w l')))) l (Ym P b) := by
      intro b
      funext l'
      by_cases h : l' = l
      · subst h; simp
      · rw [Function.update_of_ne h, Function.update_of_ne fun h' => hl l' h (hβ h')]
    simp only [h4]
    rw [← Matrix.trace_sum, ← MultilinearMap.map_update_sum, sum_Ym, MultilinearMap.map_update_zero,
      Matrix.trace_zero]
  rw [h2, ← sum_filter_add_sum_filter_not univ fun w : Fin (2 * q) → Fin k =>
    ∀ l, ∃ l', l' ≠ l ∧ w l' = w l, sum_eq_zero fun w hw => h3 w (mem_filter.1 hw).2, add_zero]
  have h5 : ∀ w : Fin (2 * q) → Fin k, ∑ x : ι → V, (f fun l => Ym P (x (β (w l)))).trace ≤
      Fintype.card (ι → V) * (Fintype.card V * 2 ^ (2 * q)) := by
    intro w
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun x _ => (le_abs_self _).trans ((abs_trace_le _).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨n, hn⟩ : ∃ n, 2 * q = n + 1 := ⟨2 * q - 1, by omega⟩
    have h6 : ∀ (m : ℕ) (hm : m = n + 1) (g : Fin m → Matrix V V ℝ), (∀ i, ‖g i‖ ≤ 2) →
        ‖(List.ofFn g).prod‖ ≤ 2 ^ m := by
      intro m hm g hg
      subst hm
      exact norm_prod_ofFn g (by norm_num) hg
    exact h6 _ hn _ fun l => Ym_norm hP _
  refine (sum_le_sum fun w _ => h5 w).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h7 : ((univ.filter fun w : Fin (2 * q) → Fin k => ∀ l, ∃ l', l' ≠ l ∧ w l' = w l).card : ℝ) ≤
      (k ^ q * q ^ (2 * q) : ℕ) := by exact_mod_cast card_words hq
  calc _ ≤ ((k ^ q * q ^ (2 * q) : ℕ) : ℝ) * (Fintype.card (ι → V) * (Fintype.card V * 2 ^ (2 * q))) :=
        mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = _ := by ring

/-- The operator norm is at most the Hilbert-Schmidt norm. -/
lemma norm_sq_le (M : Matrix V V ℝ) : ‖M‖ ^ 2 ≤ ∑ i, ∑ j, M i j ^ 2 := by
  set S := ∑ i, ∑ j, M i j ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ‖M‖ ≤ √S := by
    refine Kernel.Words.op_of_unit (Real.sqrt_nonneg _) fun a b ha hb => ?_
    refine Real.abs_le_sqrt ?_
    have h2 := sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V)) (fun p => a p.1 * b p.2) fun p => M p.1 p.2
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h2
    have h3 : ∑ i, ∑ j, (a i * b j) ^ 2 = 1 := by
      simp only [mul_pow, ← mul_sum, hb, mul_one, ha]
    simp only [h3, one_mul] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  calc ‖M‖ ^ 2 ≤ √S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = S := Real.sq_sqrt hS0

/-- For symmetric matrices `‖M‖^{2q} ≤ tr M^{2q}`, `2q` a power of two. -/
lemma norm_pow_le_trace {M : Matrix V V ℝ} (hM : M.transpose = M) (s : ℕ) :
    ‖M‖ ^ (2 * 2 ^ s) ≤ (M ^ (2 * 2 ^ s)).trace := by
  have hsym : ∀ n : ℕ, (M ^ n).transpose = M ^ n := fun n => by rw [Matrix.transpose_pow, hM]
  have h1 : ∀ s : ℕ, ‖M ^ 2 ^ s‖ = ‖M‖ ^ 2 ^ s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (M ^ 2 ^ s)
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hsym, ← pow_add, ih, ← pow_add] at h2
      rw [pow_succ, mul_two]; exact h2
  have h2 : (M ^ (2 * 2 ^ s)).trace = ∑ i, ∑ j, (M ^ 2 ^ s) i j ^ 2 := by
    rw [two_mul, pow_add, Matrix.trace]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [sq]
    congr 1
    exact congrFun (congrFun (hsym (2 ^ s)) i) j |>.symm ▸ rfl
  rw [h2, mul_comm 2, pow_mul, ← h1]
  exact norm_sq_le _

/-- **The tail of the operator norm.** -/
theorem norm_tail [Nonempty V] (hP : IsPacking P) {k s : ℕ} {β : Fin k → ι} (hβ : Function.Injective β)
    {lam : ℝ} (hl : 0 < lam) : Pr (fun x : ι → V => lam < ‖Xm P β x‖) ≤
      Fintype.card V * 2 ^ (2 * 2 ^ s) * (k ^ 2 ^ s * (2 ^ s) ^ (2 * 2 ^ s) : ℕ) / lam ^ (2 * 2 ^ s) := by
  classical
  have hc : (0 : ℝ) < Fintype.card (ι → V) := by exact_mod_cast Fintype.card_pos
  have h1 := tr_moment (P := P) hP (q := 2 ^ s) (Nat.one_le_two_pow) hβ
  have hsym : ∀ x : ι → V, (Xm P β x).transpose = Xm P β x := fun x => by
    rw [Xm, Matrix.transpose_sum]; exact sum_congr rfl fun j _ => Ym_symm P _
  have h2 : ((univ.filter fun x : ι → V => lam < ‖Xm P β x‖).card : ℝ) * lam ^ (2 * 2 ^ s) ≤
      ∑ x : ι → V, (Xm P β x ^ (2 * 2 ^ s)).trace := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun x _ _ => (pow_nonneg (norm_nonneg _) _).trans (norm_pow_le_trace (hsym x) s))
    exact (pow_le_pow_left₀ hl.le (mem_filter.1 hx).2.le _).trans (norm_pow_le_trace (hsym x) s)
  unfold Pr
  rw [div_le_div_iff₀ hc (by positivity)]
  refine le_trans ?_ ((h2.trans h1).trans (le_of_eq (mul_comm _ _)))
  refine le_of_eq ?_
  congr!

end Trace

/-! ### Intersections of rows -/

section Rows

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {P : Finset (Finset V)}

lemma mem_rot {a b c : V} : ({a, b, c} : Finset V) ∈ P ↔ ({b, c, a} : Finset V) ∈ P := by
  have : ({a, b, c} : Finset V) = {b, c, a} := by ext x; simp only [mem_insert, mem_singleton]; tauto
  rw [this]

lemma mem_swap {a b c : V} : ({a, b, c} : Finset V) ∈ P ↔ ({b, a, c} : Finset V) ∈ P := by
  rw [insert_comm]

open Classical in
/-- The points that complete `{a, b}` to a block: at most one. -/
lemma card_third_le (hP : IsPacking P) (a b : V) :
    (univ.filter fun c => ({a, b, c} : Finset V) ∈ P).card ≤ 1 :=
  card_le_one.2 fun _ hc _ hc' => third_unique hP (mem_filter.1 hc).2 (mem_filter.1 hc').2

/-- **Intersections with a fixed set.** The probability that at least `q` of the sampled points at the positions
in `I` are matched with `u` through a point of `W` is at most `(|I| m / N)^q`, `|W| ≤ m`. -/
theorem fixed_tail [Nonempty V] (hP : IsPacking P) (I : Finset ι) (u : V) (W : Finset V) {m : ℕ}
    (hW : W.card ≤ m) (q : ℕ) :
    Pr (fun x : ι → V => ∃ J ∈ I.powersetCard q, ∀ j ∈ J, ∃ w ∈ W, ({x j, u, w} : Finset V) ∈ P) ≤
      ((I.card : ℝ) * (m / Fintype.card V)) ^ q := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set S : Finset V := W.biUnion fun w => univ.filter fun r => ({u, w, r} : Finset V) ∈ P with hS
  have hSc : S.card ≤ m := by
    refine (card_biUnion_le_card_mul _ _ 1 fun w _ => card_third_le hP u w).trans ?_
    rwa [mul_one]
  have h1 : ∀ J ∈ I.powersetCard q, Pr (fun x : ι → V => ∀ j ∈ J, ∃ w ∈ W, ({x j, u, w} : Finset V) ∈ P) ≤
      ((m : ℝ) / Fintype.card V) ^ q := by
    intro J hJ
    have h2 := pr_multi (V := V) J (fun _ _ => S) m (fun _ _ _ _ _ => rfl) fun _ _ _ => hSc
    rw [(mem_powersetCard.1 hJ).2] at h2
    refine (pr_mono fun x hx j hj => ?_).trans h2
    obtain ⟨w, hw, h3⟩ := hx j hj
    exact mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨mem_univ _, mem_rot.1 h3⟩⟩
  refine (pr_exists _ _ h1).trans ?_
  rw [card_powersetCard, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Nat.choose_le_pow I.card q

/-- Two sampled points `r, r'` are matched with `u` and with `v` through the same point. -/
def Wit (P : Finset (Finset V)) (u v r r' : V) : Prop :=
  ∃ w, ({r, u, w} : Finset V) ∈ P ∧ ({r', v, w} : Finset V) ∈ P

/-- A set of pairs of positions without common positions. -/
structure IsDisj (S : Finset (ι × ι)) : Prop where
  ne : ∀ p ∈ S, ∀ p' ∈ S, p.1 ≠ p'.2
  fst : ∀ p ∈ S, ∀ p' ∈ S, p.1 = p'.1 → p = p'
  snd : ∀ p ∈ S, ∀ p' ∈ S, p.2 = p'.2 → p = p'

/-- A greedy choice: among pairs in which every position occurs at most once as the first and at most once as
the second element, a third of the pairs has no common positions. -/
lemma exists_disj (W : Finset (ι × ι)) (h0 : ∀ p ∈ W, p.1 ≠ p.2)
    (h1 : ∀ p ∈ W, ∀ p' ∈ W, p.1 = p'.1 → p = p') (h2 : ∀ p ∈ W, ∀ p' ∈ W, p.2 = p'.2 → p = p') :
    ∃ S ⊆ W, IsDisj S ∧ W.card ≤ 3 * S.card := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_max_image (W.powerset.filter fun S => IsDisj S) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, ⟨by simp, by simp, by simp⟩⟩⟩
  obtain ⟨hSW, hSd⟩ := mem_filter.1 hS
  rw [mem_powerset] at hSW
  refine ⟨S, hSW, hSd, ?_⟩
  have key : ∀ p ∈ W, p ∈ S ∨ p.1 ∈ S.image Prod.snd ∨ p.2 ∈ S.image Prod.fst := by
    intro p hp
    by_contra hn
    push Not at hn
    obtain ⟨n1, n2, n3⟩ := hn
    have hd : IsDisj (insert p S) := by
      refine ⟨fun a ha b hb => ?_, fun a ha b hb h => ?_, fun a ha b hb h => ?_⟩
      · rcases mem_insert.1 ha with ea | ha₁ <;> rcases mem_insert.1 hb with eb | hb₁
        · rw [ea, eb]; exact h0 _ hp
        · rw [ea]; exact fun h => n2 (mem_image.2 ⟨b, hb₁, h.symm⟩)
        · rw [eb]; exact fun h => n3 (mem_image.2 ⟨a, ha₁, h⟩)
        · exact hSd.ne a ha₁ b hb₁
      · exact h1 a (insert_subset hp hSW ha) b (insert_subset hp hSW hb) h
      · exact h2 a (insert_subset hp hSW ha) b (insert_subset hp hSW hb) h
    have h3 := hmax (insert p S) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hp hSW), hd⟩)
    rw [card_insert_of_notMem n1] at h3
    omega
  have hsub : W ⊆ S ∪ (W.filter fun p => p.1 ∈ S.image Prod.snd) ∪
      W.filter fun p => p.2 ∈ S.image Prod.fst := by
    intro p hp
    rw [mem_union, mem_union, mem_filter, mem_filter]
    rcases key p hp with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨hp, h⟩)
    · exact Or.inr ⟨hp, h⟩
  have c1 : (W.filter fun p => p.1 ∈ S.image Prod.snd).card ≤ S.card :=
    (card_le_card_of_injOn Prod.fst (fun p hp => (mem_filter.1 hp).2) fun p hp p' hp' h =>
      h1 p (mem_filter.1 hp).1 p' (mem_filter.1 hp').1 h).trans card_image_le
  have c2 : (W.filter fun p => p.2 ∈ S.image Prod.fst).card ≤ S.card :=
    (card_le_card_of_injOn Prod.snd (fun p hp => (mem_filter.1 hp).2) fun p hp p' hp' h =>
      h2 p (mem_filter.1 hp).1 p' (mem_filter.1 hp').1 h).trans card_image_le
  have c3 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  omega

/-- **Intersections of two moving rows.** The probability that `q` pairs of positions without common positions
are all witnesses is at most `(n² / N)^q`, where `n` is the number of positions. -/
theorem wit_tail [Nonempty V] (hP : IsPacking P) (u v : V) (q : ℕ) :
    Pr (fun x : ι → V => ∃ S ∈ (univ : Finset (ι × ι)).powersetCard q, IsDisj S ∧
      ∀ p ∈ S, Wit P u v (x p.1) (x p.2)) ≤ ((Fintype.card ι : ℝ) ^ 2 * (1 / Fintype.card V)) ^ q := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ S ∈ (univ : Finset (ι × ι)).powersetCard q, Pr (fun x : ι → V => IsDisj S ∧
      ∀ p ∈ S, Wit P u v (x p.1) (x p.2)) ≤ (1 / (Fintype.card V : ℝ)) ^ q := by
    intro S hS
    by_cases hd : IsDisj S
    swap
    · have : Pr (fun x : ι → V => IsDisj S ∧ ∀ p ∈ S, Wit P u v (x p.1) (x p.2)) = 0 := by
        unfold Pr; simp [hd]
      rw [this]; positivity
    -- the admissible values at the second positions
    let T : ι → (ι → V) → Finset V := fun j x => univ.filter fun r' =>
      ∃ p ∈ S, p.2 = j ∧ Wit P u v (x p.1) r'
    have hT : ∀ j ∈ S.image Prod.snd, ∀ x, (T j x).card ≤ 1 := by
      intro j _ x
      refine card_le_one.2 fun r hr r' hr' => ?_
      obtain ⟨p, hp, hpj, w, h2, h3⟩ := (mem_filter.1 hr).2
      obtain ⟨p', hp', hpj', w', h2', h3'⟩ := (mem_filter.1 hr').2
      obtain rfl := hd.snd p hp p' hp' (hpj.trans hpj'.symm)
      obtain rfl := third_unique hP h2 h2'
      exact third_unique hP (mem_rot.1 h3) (mem_rot.1 h3')
    have h2 := pr_multi (V := V) (S.image Prod.snd) T 1 (fun j hj x x' h => by
      ext r'
      simp only [T, mem_filter, mem_univ, true_and]
      refine exists_congr fun p => and_congr_right fun hp => and_congr_right fun _ => ?_
      rw [h p.1 fun h3 => by
        obtain ⟨p', hp', h4⟩ := mem_image.1 h3
        exact hd.ne p hp p' hp' h4.symm]) hT
    rw [card_image_of_injOn fun p hp p' hp' h => hd.snd p hp p' hp' h, (mem_powersetCard.1 hS).2,
      Nat.cast_one] at h2
    refine (pr_mono fun x hx j hj => ?_).trans h2
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hj
    exact mem_filter.2 ⟨mem_univ _, p, hp, rfl, hx.2 p hp⟩
  refine (pr_exists _ _ h1).trans ?_
  rw [card_powersetCard, mul_pow, card_univ, Fintype.card_prod, ← pow_two]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Nat.choose_le_pow (Fintype.card ι ^ 2) q

end Rows

/-! ### Admissibility -/

section Admissible

variable {V : Type} [Fintype V] [DecidableEq V] {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : SimpleGraph V} {d : V → ℕ} {P : Finset (Finset V)} {f₀ d₀ : ℕ}

/-- The events that can prevent admissibility, for a sample `x`. The graph `L` of all pairs that are not covered
is the union of `F` and the free leave. -/
def BadA (F : SimpleGraph V) (d : V → ℕ) (P : Finset (Finset V)) (f₀ d₀ : ℕ) (x : ι → V) : Prop :=
  (∃ a, forbDeg F (x a) ≠ f₀ ∨ d (x a) ≠ d₀) ∨
  (∃ a b, a ≠ b ∧ (leaveGraph P).Adj (x a) (x b)) ∨
  (∃ a b e, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ ({x a, x b, x e} : Finset V) ∈ P) ∨
  (∃ a b, a ≠ b ∧ ∃ v, (leaveGraph P).Adj (x a) v ∧ (leaveGraph P).Adj (x b) v) ∨
  (∃ a b a' b', a ≠ b' ∧ b ≠ b' ∧ a' ≠ b' ∧ ∃ v, ({x a, x b, v} : Finset V) ∈ P ∧
    ({x a', x b', v} : Finset V) ∈ P) ∨
  ∃ a b e, a ≠ e ∧ b ≠ e ∧ ∃ v, ({x a, x b, v} : Finset V) ∈ P ∧ (leaveGraph P).Adj (x e) v

/-- Without these events a sequence of different points is admissible. -/
theorem admissible_of (hP : P ∈ host F d) {x : ι ↪ V} (hx : ¬BadA F d P f₀ d₀ x) :
    Admissible F f₀ d₀ P (univ.map x) := by
  obtain ⟨h1, h2, h3⟩ := mem_host.1 hP
  unfold BadA at hx
  push Not at hx
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hx
  have hm : ∀ {r}, r ∈ univ.map x → ∃ a, x a = r := fun hr => by simpa using hr
  have hfl : ∀ {r v}, (freeLeave F P).Adj r v → (leaveGraph P).Adj r v := fun h => h.1
  have hout : ∀ r ∈ univ.map x, ∀ v, (leaveGraph P).Adj r v → v ∉ univ.map x := by
    intro r hr v h hv
    obtain ⟨a, rfl⟩ := hm hr
    obtain ⟨b, rfl⟩ := hm hv
    exact b2 a b (fun h' => h.ne (by rw [h'])) h
  have hcom : ∀ r ∈ univ.map x, ∀ s ∈ univ.map x, r ≠ s → ∀ v, (leaveGraph P).Adj r v →
      ¬(leaveGraph P).Adj s v := by
    intro r hr s hs hrs v h h'
    obtain ⟨a, rfl⟩ := hm hr
    obtain ⟨b, rfl⟩ := hm hs
    exact b4 a b (fun h' => hrs (by rw [h'])) v h h'
  have hthird : ∀ r ∈ univ.map x, ∀ s ∈ univ.map x, ∀ t ∈ univ.map x, s ≠ t → ∀ v,
      ({s, t, v} : Finset V) ∈ P → ¬(leaveGraph P).Adj r v := by
    intro r hr s hs t ht hst v hv h
    obtain ⟨e, rfl⟩ := hm hr
    obtain ⟨a, rfl⟩ := hm hs
    obtain ⟨b, rfl⟩ := hm ht
    by_cases hae : a = e
    · subst hae; exact h.2 _ hv ⟨by simp, by simp⟩
    by_cases hbe : b = e
    · subst hbe; exact h.2 _ hv ⟨by simp, by simp⟩
    exact b6 a b e hae hbe v hv h
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr s hs hrs => ?_, fun r hr v h => hout r hr v (h2 h),
    fun r hr v h => hout r hr v h.1, fun r hr s hs hrs v h h' => hcom r hr s hs hrs v (h2 h) (h2 h'),
    fun r hr s hs hrs v h h' => hcom r hr s hs hrs v h.1 h'.1, fun r hr s hs v h h' => ?_,
    fun r hr s hs t ht hst v hv h => hthird r hr s hs t ht hst v hv (h2 h),
    fun r hr s hs t ht hst v hv h => hthird r hr s hs t ht hst v hv h.1,
    fun r hr s hs r' hr' s' hs' hrs hrs' v hv hv' => ?_⟩
  · obtain ⟨a, rfl⟩ := hm hr; exact (b1 a).1
  · obtain ⟨a, rfl⟩ := hm hr; rw [h3]; exact (b1 a).2
  · obtain ⟨a, rfl⟩ := hm hr
    obtain ⟨b, rfl⟩ := hm hs
    have hab : a ≠ b := fun h => hrs (by rw [h])
    rcases cases_pair (F := F) h1 hrs with h | h | ⟨w, hw⟩
    · exact absurd h.1 (b2 a b hab)
    · exact absurd (h2 h) (b2 a b hab)
    · refine ⟨w, fun hwR => ?_, hw⟩
      obtain ⟨e, rfl⟩ := hm hwR
      obtain ⟨-, n1, n2⟩ := ne_of_card_triple (h1.1 _ hw)
      exact b3 a b e hab (fun h => n1 (by rw [h])) (fun h => n2 (by rw [h])) hw
  · by_cases hrs : r = s
    · subst hrs; exact h'.2 h
    · exact hcom r hr s hs hrs v (h2 h) h'.1
  · by_contra hne
    -- a common point makes the two blocks equal
    have hbl : ∀ p, p ∈ ({r, s} : Finset V) → p ∈ ({r', s'} : Finset V) → False := by
      intro p hp hp'
      refine hne ?_
      obtain ⟨-, n1, n2⟩ := ne_of_card_triple (h1.1 _ hv)
      obtain ⟨-, n1', n2'⟩ := ne_of_card_triple (h1.1 _ hv')
      have hpv : p ≠ v := by
        rcases mem_insert.1 hp with rfl | hp
        · exact n1
        · rw [mem_singleton.1 hp]; exact n2
      have he := h1.eq_of_mem hv hv' hpv (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto) (by simp)
        (by simp only [mem_insert, mem_singleton] at hp' ⊢; tauto) (by simp)
      have e1 : ({r, s} : Finset V) = ({r, s, v} : Finset V).erase v := by
        ext y; simp only [mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl)
          exacts [⟨n1, Or.inl rfl⟩, ⟨n2, Or.inr (Or.inl rfl)⟩]
        · tauto
      have e2 : ({r', s'} : Finset V) = ({r', s', v} : Finset V).erase v := by
        ext y; simp only [mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl)
          exacts [⟨n1', Or.inl rfl⟩, ⟨n2', Or.inr (Or.inl rfl)⟩]
        · tauto
      rw [e1, e2, he]
    obtain ⟨a, rfl⟩ := hm hr
    obtain ⟨b, rfl⟩ := hm hs
    obtain ⟨a', rfl⟩ := hm hr'
    obtain ⟨b', rfl⟩ := hm hs'
    exact b5 a b a' b' (fun h => hbl (x a) (by simp) (by rw [h]; simp))
      (fun h => hbl (x b) (by simp) (by rw [h]; simp)) (fun h => hrs' (by rw [h])) v hv hv'

/-- **The probability of the exceptional events.** Here `n` is the number of positions, `m` bounds the number of
atypical points, and `Δ` bounds the degrees in `L`. -/
theorem badA_tail [Nonempty V] (hP : IsPacking P) {m Δ : ℕ} (hΔ : ∀ v, (nbh (leaveGraph P) v).card ≤ Δ)
    (hm : (univ.filter fun v => forbDeg F v ≠ f₀ ∨ d v ≠ d₀).card ≤ m) :
    Pr (fun x : ι → V => BadA F d P f₀ d₀ x) ≤
      ((Fintype.card ι : ℝ) * m + Fintype.card ι ^ 2 * Δ + Fintype.card ι ^ 3 + Fintype.card ι ^ 2 * Δ ^ 2 +
        Fintype.card ι ^ 4 + Fintype.card ι ^ 3 * Δ) / Fintype.card V := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set n := Fintype.card ι with hn
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  have hcom : ∀ a b, ((univ.filter fun c => ({a, b, c} : Finset V) ∈ P).biUnion
      fun v => nbh (leaveGraph P) v).card ≤ Δ := fun a b => by
    refine (card_biUnion_le_card_mul _ _ Δ fun v _ => hΔ v).trans ?_
    calc _ ≤ 1 * Δ := Nat.mul_le_mul_right _ (card_third_le hP a b)
      _ = Δ := one_mul _
  have t1 : Pr (fun x : ι → V => ∃ a, forbDeg F (x a) ≠ f₀ ∨ d (x a) ≠ d₀) ≤ n * (m / N) := by
    have h := pr_exists (V := V) (univ : Finset ι) (fun a x => forbDeg F (x a) ≠ f₀ ∨ d (x a) ≠ d₀)
      (b := (m : ℝ) / N) fun a _ => pr_one a (fun _ => univ.filter fun v => forbDeg F v ≠ f₀ ∨ d v ≠ d₀) m
        (fun _ _ _ => rfl) (fun _ => hm) fun x hx => mem_filter.2 ⟨mem_univ _, hx⟩
    rw [card_univ] at h
    exact (pr_mono fun x ⟨a, ha⟩ => ⟨a, mem_univ _, ha⟩).trans h
  have t2 : Pr (fun x : ι → V => ∃ a b, a ≠ b ∧ (leaveGraph P).Adj (x a) (x b)) ≤ (n ^ 2 : ℕ) * (Δ / N) := by
    have h := pr_exists (V := V) (univ : Finset (ι × ι)) (fun p x => p.1 ≠ p.2 ∧
      (leaveGraph P).Adj (x p.1) (x p.2)) (b := (Δ : ℝ) / N) fun p _ => by
        by_cases hp : p.1 = p.2
        · refine (pr_mono (E' := fun _ => False) fun x hx => hx.1 hp).trans ?_
          have : Pr (fun _ : ι → V => False) = 0 := by unfold Pr; simp
          rw [this]; positivity
        · exact pr_one p.2 (fun x => nbh (leaveGraph P) (x p.1)) Δ
            (fun x x' h => by simp only [h p.1 hp]) (fun x => hΔ _) fun x hx => mem_nbh.2 hx.2
    rw [card_univ, Fintype.card_prod, ← pow_two] at h
    exact (pr_mono fun x ⟨a, b, h⟩ => ⟨(a, b), mem_univ _, h⟩).trans h
  have t3 : Pr (fun x : ι → V => ∃ a b e, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ ({x a, x b, x e} : Finset V) ∈ P) ≤
      (n ^ 3 : ℕ) * (1 / N) := by
    have h := pr_exists (V := V) (univ : Finset (ι × ι × ι)) (fun p x => p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
      ({x p.1, x p.2.1, x p.2.2} : Finset V) ∈ P) (b := 1 / N) fun p _ => by
        by_cases hp : p.1 = p.2.2 ∨ p.2.1 = p.2.2
        · refine (pr_mono (E' := fun _ => False) fun x hx => hp.elim hx.1 hx.2.1).trans ?_
          have : Pr (fun _ : ι → V => False) = 0 := by unfold Pr; simp
          rw [this]; positivity
        · push Not at hp
          have h2 := pr_one (V := V) p.2.2 (fun x => univ.filter fun c => ({x p.1, x p.2.1, c} : Finset V) ∈ P) 1
            (E := fun x => p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧ ({x p.1, x p.2.1, x p.2.2} : Finset V) ∈ P)
            (fun x x' h => by simp only [h p.1 hp.1, h p.2.1 hp.2]) (fun x => card_third_le hP _ _)
            fun x hx => mem_filter.2 ⟨mem_univ _, hx.2.2⟩
          rwa [Nat.cast_one] at h2
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, show n * (n * n) = n ^ 3 by ring] at h
    exact (pr_mono fun x ⟨a, b, e, _, h1, h2, h3⟩ => ⟨(a, b, e), mem_univ _, h1, h2, h3⟩).trans h
  have t4 : Pr (fun x : ι → V => ∃ a b, a ≠ b ∧ ∃ v, (leaveGraph P).Adj (x a) v ∧
      (leaveGraph P).Adj (x b) v) ≤ (n ^ 2 : ℕ) * ((Δ ^ 2 : ℕ) / N) := by
    have h := pr_exists (V := V) (univ : Finset (ι × ι)) (fun p x => p.1 ≠ p.2 ∧
      ∃ v, (leaveGraph P).Adj (x p.1) v ∧ (leaveGraph P).Adj (x p.2) v) (b := ((Δ ^ 2 : ℕ) : ℝ) / N)
      fun p _ => by
        by_cases hp : p.1 = p.2
        · refine (pr_mono (E' := fun _ => False) fun x hx => hx.1 hp).trans ?_
          have : Pr (fun _ : ι → V => False) = 0 := by unfold Pr; simp
          rw [this]; positivity
        · refine pr_one p.2 (fun x => (nbh (leaveGraph P) (x p.1)).biUnion fun v => nbh (leaveGraph P) v)
            (Δ ^ 2) (fun x x' h => by simp only [h p.1 hp]) (fun x => ?_) fun x hx => ?_
          · refine (card_biUnion_le_card_mul _ _ Δ fun v _ => hΔ v).trans ?_
            rw [sq]; exact Nat.mul_le_mul_right _ (hΔ _)
          · obtain ⟨-, v, h1, h2⟩ := hx
            exact mem_biUnion.2 ⟨v, mem_nbh.2 h1, mem_nbh.2 h2.symm⟩
    rw [card_univ, Fintype.card_prod, ← pow_two] at h
    exact (pr_mono fun x ⟨a, b, h⟩ => ⟨(a, b), mem_univ _, h⟩).trans h
  have t5 : Pr (fun x : ι → V => ∃ a b a' b', a ≠ b' ∧ b ≠ b' ∧ a' ≠ b' ∧ ∃ v,
      ({x a, x b, v} : Finset V) ∈ P ∧ ({x a', x b', v} : Finset V) ∈ P) ≤ (n ^ 4 : ℕ) * (1 / N) := by
    have h := pr_exists (V := V) (univ : Finset (ι × ι × ι × ι)) (fun p x => p.1 ≠ p.2.2.2 ∧ p.2.1 ≠ p.2.2.2 ∧
      p.2.2.1 ≠ p.2.2.2 ∧ ∃ v, ({x p.1, x p.2.1, v} : Finset V) ∈ P ∧
        ({x p.2.2.1, x p.2.2.2, v} : Finset V) ∈ P) (b := 1 / N) fun p _ => by
        by_cases hp : p.1 = p.2.2.2 ∨ p.2.1 = p.2.2.2 ∨ p.2.2.1 = p.2.2.2
        · refine (pr_mono (E' := fun _ => False) fun x hx => ?_).trans ?_
          · rcases hp with h | h | h
            exacts [hx.1 h, hx.2.1 h, hx.2.2.1 h]
          have : Pr (fun _ : ι → V => False) = 0 := by unfold Pr; simp
          rw [this]; positivity
        · push Not at hp
          have h2 := pr_one (V := V) p.2.2.2 (fun x => univ.filter fun c => ∃ v,
              ({x p.1, x p.2.1, v} : Finset V) ∈ P ∧ ({x p.2.2.1, c, v} : Finset V) ∈ P) 1
            (E := fun x => p.1 ≠ p.2.2.2 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2 ∧ ∃ v,
              ({x p.1, x p.2.1, v} : Finset V) ∈ P ∧ ({x p.2.2.1, x p.2.2.2, v} : Finset V) ∈ P)
            (fun x x' h => by simp only [h p.1 hp.1, h p.2.1 hp.2.1, h p.2.2.1 hp.2.2])
            (fun x => card_le_one.2 fun c hc c' hc' => ?_)
            fun x hx => mem_filter.2 ⟨mem_univ _, hx.2.2.2⟩
          · rwa [Nat.cast_one] at h2
          · obtain ⟨v, h1, h2⟩ := (mem_filter.1 hc).2
            obtain ⟨v', h1', h2'⟩ := (mem_filter.1 hc').2
            obtain rfl := third_unique hP h1 h1'
            exact third_unique hP (mem_rot.1 (mem_rot.1 h2)) (mem_rot.1 (mem_rot.1 h2'))
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      show n * (n * (n * n)) = n ^ 4 by ring] at h
    exact (pr_mono fun x ⟨a, b, a', b', h⟩ => ⟨(a, b, a', b'), mem_univ _, h⟩).trans h
  have t6 : Pr (fun x : ι → V => ∃ a b e, a ≠ e ∧ b ≠ e ∧ ∃ v, ({x a, x b, v} : Finset V) ∈ P ∧
      (leaveGraph P).Adj (x e) v) ≤ (n ^ 3 : ℕ) * (Δ / N) := by
    have h := pr_exists (V := V) (univ : Finset (ι × ι × ι)) (fun p x => p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
      ∃ v, ({x p.1, x p.2.1, v} : Finset V) ∈ P ∧ (leaveGraph P).Adj (x p.2.2) v) (b := (Δ : ℝ) / N)
      fun p _ => by
        by_cases hp : p.1 = p.2.2 ∨ p.2.1 = p.2.2
        · refine (pr_mono (E' := fun _ => False) fun x hx => hp.elim hx.1 hx.2.1).trans ?_
          have : Pr (fun _ : ι → V => False) = 0 := by unfold Pr; simp
          rw [this]; positivity
        · push Not at hp
          refine pr_one (V := V) p.2.2 (fun x => (univ.filter fun c => ({x p.1, x p.2.1, c} : Finset V) ∈
              P).biUnion fun v => nbh (leaveGraph P) v) Δ
            (fun x x' h => by simp only [h p.1 hp.1, h p.2.1 hp.2]) (fun x => hcom _ _) fun x hx => ?_
          obtain ⟨-, -, v, h1, h2⟩ := hx
          exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ _, h1⟩, mem_nbh.2 h2.symm⟩
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, show n * (n * n) = n ^ 3 by ring] at h
    exact (pr_mono fun x ⟨a, b, e, h⟩ => ⟨(a, b, e), mem_univ _, h⟩).trans h
  unfold BadA
  refine (pr_or _ _).trans ((add_le_add t1 ((pr_or _ _).trans (add_le_add t2 ((pr_or _ _).trans
    (add_le_add t3 ((pr_or _ _).trans (add_le_add t4 ((pr_or _ _).trans (add_le_add t5 t6))))))))).trans
      (le_of_eq ?_))
  push_cast
  ring

end Admissible

/-! ### Good pairs -/

section Good

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {F : SimpleGraph V} {d : V → ℕ}
  {P : Finset (Finset V)}

/-- The graph `T_i`: the union of the matchings `M_r` of the points of the group `R_i`. -/
noncomputable def sGraph (P : Finset (Finset V)) (ρ : Seq3 k V) (i : Fin 3) : SimpleGraph (Outside (pts ρ)) :=
  groupGraph (grp ρ) (linkGraph (pts ρ) P) i

lemma sGraph_adj {ρ : Seq3 k V} {i : Fin 3} {u v : Outside (pts ρ)} : (sGraph P ρ i).Adj u v ↔
    u ≠ v ∧ ∃ j, ({ρ (i, j), (u : V), (v : V)} : Finset V) ∈ P := by
  constructor
  · rintro ⟨r, hr, hne, h⟩
    refine ⟨hne, (pos ρ r).2, ?_⟩
    have : ρ (i, (pos ρ r).2) = r := by rw [← hr]; exact pos_spec ρ r
    rw [this]; exact h
  · rintro ⟨hne, j, h⟩
    exact ⟨ptAt ρ (i, j), by rw [grp, pos_ptAt], hne, h⟩

/-- The graph `F_* + A' + ∑_{i' ≠ i} T_{i'}` on `V'`. -/
def others (F : SimpleGraph V) (P : Finset (Finset V)) (ρ : Seq3 k V) (i : Fin 3) :
    SimpleGraph (Outside (pts ρ)) where
  Adj u v := F.Adj u v ∨ (freeLeave F P).Adj u v ∨ ∃ i', i' ≠ i ∧ (sGraph P ρ i').Adj u v
  symm := ⟨fun _ _ h => h.imp (fun h => h.symm) (Or.imp (fun h => h.symm)
    fun ⟨i', h, h'⟩ => ⟨i', h, h'.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) fun h => h.elim (fun h => h.ne rfl)
    fun ⟨_, _, h⟩ => h.ne rfl⟩

/-- **Good pairs** (7.16): `T_i ∈ 𝒢_1(F_* + A' + ∑_{i' ≠ i} T_{i'})` on `V'` for `i = 1, 2, 3`. -/
def GoodPair (k : ℕ) (F : SimpleGraph V) (P : Finset (Finset V)) (ρ : Seq3 k V) : Prop :=
  ∀ i, GoodGraph k 1 (others F P ρ i) (sGraph P ρ i)

lemma adj_sGraph (hP : IsPacking P) (ρ : Seq3 k V) (i : Fin 3) (u v : Outside (pts ρ)) :
    adj (sGraph P ρ i) u v = ∑ j, Qm P (ρ (i, j)) u v := by
  by_cases h : (sGraph P ρ i).Adj u v
  · obtain ⟨-, j, hj⟩ := sGraph_adj.1 h
    rw [adj_of h, sum_eq_single j, Qm_apply, ite_eq_left hj]
    · intro j' _ hne
      rw [Qm_apply, ite_eq_right]
      intro hj'
      have := third_unique hP (mem_rot.1 hj) (mem_rot.1 hj')
      exact hne (Prod.ext_iff.1 (ρ.injective this)).2.symm
    · exact fun h => absurd (mem_univ j) h
  · rw [adj_of_not h]
    symm
    refine sum_eq_zero fun j _ => ?_
    rw [Qm_apply, ite_eq_right]
    intro hj
    exact h (sGraph_adj.2 ⟨fun he => (ne_of_card_triple (hP.1 _ hj)).2.2 (congrArg Subtype.val he), j, hj⟩)

/-- The mean of the matchings: `(J - I - F - A) / N`. -/
lemma Qmean_apply (hP : IsPacking P) (u v : V) [Decidable (u = v ∨ (leaveGraph P).Adj u v)] :
    Qmean P u v = (Fintype.card V : ℝ)⁻¹ * (1 - if u = v ∨ (leaveGraph P).Adj u v then 1 else 0) := by
  rw [Qmean, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  simp only [Qm_apply]
  split_ifs with h
  · rw [sub_self]
    refine sum_eq_zero fun r _ => ite_eq_right fun hr => ?_
    rcases h with h | h
    · exact (ne_of_card_triple (hP.1 _ hr)).2.2 h
    · exact h.2 _ hr ⟨by simp, by simp⟩
  · push Not at h
    obtain ⟨hne, h⟩ := h
    rw [leaveGraph_adj] at h
    push Not at h
    obtain ⟨b, hb, hu, hv⟩ := h hne
    obtain ⟨w, -, -, hw⟩ := exists_third (hP.1 b hb) hne hu hv
    have hw' : ({w, u, v} : Finset V) ∈ P := mem_rot.2 (hw ▸ hb)
    rw [sub_zero, sum_eq_single w, ite_eq_left hw']
    · intro r _ hr
      exact ite_eq_right fun h' => hr (third_unique hP (mem_rot.1 h') (mem_rot.1 hw'))
    · exact fun h => absurd (mem_univ w) h

/-- A rectangle sum is at most the operator norm. -/
lemma rect_le_norm (M : Matrix V V ℝ) (S T : Finset V) :
    |∑ u ∈ S, ∑ v ∈ T, M u v| ≤ ‖M‖ * √((S.card : ℝ) * T.card) := by
  have h1 := Kernel.Words.bilinear_le M (fun u => if u ∈ S then 1 else 0) fun v => if v ∈ T then 1 else 0
  have h2 : ∀ S : Finset V, ∑ u, (if u ∈ S then (1 : ℝ) else 0) ^ 2 = S.card := fun S => by
    simp [ite_pow]
  rw [h2, h2] at h1
  have h3 : ∑ u, ∑ v, (if u ∈ S then (1 : ℝ) else 0) * M u v * (if v ∈ T then 1 else 0) =
      ∑ u ∈ S, ∑ v ∈ T, M u v := by
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [← sum_filter_add_sum_filter_not univ fun u => u ∈ S]
    rw [show ∑ u ∈ univ.filter (fun u => ¬u ∈ S), ∑ v, (if v ∈ T then if u ∈ S then M u v else 0 else 0) = 0
      from sum_eq_zero fun u hu => sum_eq_zero fun v _ => by simp [(mem_filter.1 hu).2], add_zero,
      filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun u hu => ?_
    simp [hu]
  rw [h3] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring

/-- The mean of the matchings is close to `J / N` on rectangles. -/
lemma rect_Qmean (hP : IsPacking P) {Δ : ℕ} (hΔ : ∀ v, (nbh (leaveGraph P) v).card ≤ Δ)
    (hN : 0 < Fintype.card V) (S T : Finset V) :
    |∑ u ∈ S, ∑ v ∈ T, Qmean P u v - (S.card : ℝ) * T.card / Fintype.card V| ≤
      (Δ + 1) / Fintype.card V * √((S.card : ℝ) * T.card) := by
  classical
  have hN' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hN
  set f : V → V → ℝ := fun u v => if u = v ∨ (leaveGraph P).Adj u v then 1 else 0 with hf
  have hrow : ∀ (T : Finset V) u, ∑ v ∈ T, f u v ≤ Δ + 1 := by
    intro T u
    rw [hf]
    simp only
    rw [sum_boole]
    have h1 : (T.filter fun v => u = v ∨ (leaveGraph P).Adj u v) ⊆ insert u (nbh (leaveGraph P) u) := by
      intro v hv
      rcases (mem_filter.1 hv).2 with h | h
      · rw [h]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_nbh.2 h)
    have h2 := (card_le_card h1).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (hΔ u)))
    exact_mod_cast h2
  have hfs : ∀ u v, f u v = f v u := fun u v => by
    simp only [hf, eq_comm (a := u), SimpleGraph.adj_comm _ u v]
  have h0 : 0 ≤ ∑ u ∈ S, ∑ v ∈ T, f u v := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    simp only [hf]; split_ifs <;> norm_num
  have h1 : ∑ u ∈ S, ∑ v ∈ T, f u v ≤ S.card * (Δ + 1) := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun u _ => hrow T u
  have h2 : ∑ u ∈ S, ∑ v ∈ T, f u v ≤ T.card * (Δ + 1) := by
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun v _ => ?_
    simp only [hfs _ v]; exact hrow S v
  have h3 : ∑ u ∈ S, ∑ v ∈ T, f u v ≤ √((S.card : ℝ) * T.card) * (Δ + 1) := by
    rcases le_total (S.card : ℝ) T.card with h | h
    · refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact Real.le_sqrt_of_sq_le (by rw [sq]; gcongr)
    · refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact Real.le_sqrt_of_sq_le (by rw [sq]; gcongr)
  have e : ∑ u ∈ S, ∑ v ∈ T, Qmean P u v - (S.card : ℝ) * T.card / Fintype.card V =
      -((Fintype.card V : ℝ)⁻¹ * ∑ u ∈ S, ∑ v ∈ T, f u v) := by
    simp only [Qmean_apply hP, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    field_simp
    simp only [hf]
    ring
  rw [e, abs_neg, abs_of_nonneg (by positivity), inv_mul_eq_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hN'.le
  linarith

/-- The events that can prevent goodness. -/
def BadG (P : Finset (Finset V)) (k q : ℕ) (lam : ℝ) (x : Fin 3 × Fin k → V) : Prop :=
  (∃ i, lam < ‖Xm P (fun j => (i, j)) x‖) ∨
  (∃ p : Fin 3 × V × V, ∃ J ∈ ((univ : Finset (Fin k)).map ⟨fun j => (p.1, j), fun _ _ h =>
      (Prod.ext_iff.1 h).2⟩).powersetCard q,
    ∀ a ∈ J, ∃ w ∈ nbh (leaveGraph P) p.2.2, ({x a, p.2.1, w} : Finset V) ∈ P) ∨
  ∃ p : V × V, ∃ S ∈ (univ : Finset ((Fin 3 × Fin k) × (Fin 3 × Fin k))).powersetCard q, IsDisj S ∧
    ∀ a ∈ S, Wit P p.1 p.2 (x a.1) (x a.2)

section Rows

variable {ρ : Seq3 k V} {q : ℕ} {lam : ℝ}

/-- Two moving rows have at most `3 q` common points. -/
lemma rows_le (hP : IsPacking P) (hx : ¬BadG P k q lam ρ) (i i' : Fin 3) (u v : Outside (pts ρ))
    (h : u ≠ v ∨ i ≠ i') : (nbh (sGraph P ρ i) u ∩ nbh (sGraph P ρ i') v).card ≤ 3 * q := by
  classical
  set I := nbh (sGraph P ρ i) u ∩ nbh (sGraph P ρ i') v with hI
  have h1 : ∀ w : I, ∃ j j', ({ρ (i, j), (u : V), (w : Outside (pts ρ)).1} : Finset V) ∈ P ∧
      ({ρ (i', j'), (v : V), (w : Outside (pts ρ)).1} : Finset V) ∈ P := by
    intro w
    obtain ⟨h2, h3⟩ := mem_inter.1 w.2
    obtain ⟨-, j, hj⟩ := sGraph_adj.1 (mem_nbh.1 h2)
    obtain ⟨-, j', hj'⟩ := sGraph_adj.1 (mem_nbh.1 h3)
    exact ⟨j, j', hj, hj'⟩
  choose a b ha hb using h1
  let f : I → (Fin 3 × Fin k) × (Fin 3 × Fin k) := fun w => ((i, a w), (i', b w))
  have f1 : ∀ w w', (f w).1 = (f w').1 → w = w' := by
    intro w w' he
    have h2 := ha w
    rw [show (i, a w) = (i, a w') from he] at h2
    exact Subtype.ext (Subtype.ext (third_unique hP h2 (ha w')))
  have f2 : ∀ w w', (f w).2 = (f w').2 → w = w' := by
    intro w w' he
    have h2 := hb w
    rw [show (i', b w) = (i', b w') from he] at h2
    exact Subtype.ext (Subtype.ext (third_unique hP h2 (hb w')))
  obtain ⟨S, hS, hd, hc⟩ := exists_disj (univ.image f) (fun p hp => by
      obtain ⟨w, -, rfl⟩ := mem_image.1 hp
      intro he
      have he' : (i, a w) = (i', b w) := he
      have h2 := ha w
      rw [he'] at h2
      have h3 := third_unique hP (mem_swap.1 (mem_rot.1 (mem_swap.1 h2)))
        (mem_swap.1 (mem_rot.1 (mem_swap.1 (hb w))))
      rcases h with h | h
      · exact h (Subtype.ext h3)
      · exact h (Prod.ext_iff.1 he').1)
    (fun p hp p' hp' he => by
      obtain ⟨w, -, rfl⟩ := mem_image.1 hp
      obtain ⟨w', -, rfl⟩ := mem_image.1 hp'
      rw [f1 w w' he])
    (fun p hp p' hp' he => by
      obtain ⟨w, -, rfl⟩ := mem_image.1 hp
      obtain ⟨w', -, rfl⟩ := mem_image.1 hp'
      rw [f2 w w' he])
  rw [card_image_of_injective _ fun w w' he => f1 w w' (congrArg Prod.fst he), card_univ,
    Fintype.card_coe] at hc
  refine hc.trans (Nat.mul_le_mul_left 3 ?_)
  by_contra hq
  push Not at hq
  obtain ⟨S', hS', hc'⟩ := exists_subset_card_eq hq.le
  refine hx (Or.inr (Or.inr ⟨(u, v), S', mem_powersetCard.2 ⟨subset_univ _, hc'⟩,
    ⟨fun p hp p' hp' => hd.ne p (hS' hp) p' (hS' hp'), fun p hp p' hp' => hd.fst p (hS' hp) p' (hS' hp'),
      fun p hp p' hp' => hd.snd p (hS' hp) p' (hS' hp')⟩, fun p hp => ?_⟩))
  obtain ⟨w, -, rfl⟩ := mem_image.1 (hS (hS' hp))
  exact ⟨w, ha w, hb w⟩

/-- A moving row has fewer than `q` points in a fixed row of `F + A`. -/
lemma fixed_le (hP : IsPacking P) (hx : ¬BadG P k q lam ρ) (i : Fin 3) (u v : Outside (pts ρ)) :
    ((nbh (sGraph P ρ i) u).filter fun w : Outside (pts ρ) => (leaveGraph P).Adj (v : V) w).card ≤ q := by
  classical
  set I := (nbh (sGraph P ρ i) u).filter fun w : Outside (pts ρ) => (leaveGraph P).Adj (v : V) w with hI
  have h1 : ∀ w : I, ∃ j, ({ρ (i, j), (u : V), (w : Outside (pts ρ)).1} : Finset V) ∈ P := by
    intro w
    obtain ⟨-, j, hj⟩ := sGraph_adj.1 (mem_nbh.1 (mem_filter.1 w.2).1)
    exact ⟨j, hj⟩
  choose a ha using h1
  have hinj : Function.Injective fun w : I => (i, a w) := by
    intro w w' he
    have h2 := ha w
    rw [show (i, a w) = (i, a w') from he] at h2
    exact Subtype.ext (Subtype.ext (third_unique hP h2 (ha w')))
  by_contra hq
  push Not at hq
  rw [← Fintype.card_coe, ← card_univ, ← card_image_of_injective _ hinj] at hq
  obtain ⟨J, hJ, hc⟩ := exists_subset_card_eq hq.le
  refine hx (Or.inr (Or.inl ⟨(i, u, v), J, mem_powersetCard.2 ⟨fun p hp => ?_, hc⟩, fun p hp => ?_⟩))
  · obtain ⟨w, -, rfl⟩ := mem_image.1 (hJ hp)
    exact mem_map.2 ⟨a w, mem_univ _, rfl⟩
  · obtain ⟨w, -, rfl⟩ := mem_image.1 (hJ hp)
    exact ⟨w, mem_nbh.2 (mem_filter.1 w.2).2, ha w⟩

/-- **Goodness** without the exceptional events. -/
theorem good_of (hPh : P ∈ host F d) (hx : ¬BadG P k q lam ρ) {Δ : ℕ}
    (hΔ : ∀ v, (nbh (leaveGraph P) v).card ≤ Δ) (hN : 6 * k < Fintype.card V)
    (hrow : 7 * (q : ℝ) ≤ (k : ℝ) ^ (7 / 10 : ℝ))
    (hrect : lam + k / Fintype.card V * (Δ + 1 + 3 * k) ≤ (k : ℝ) ^ (9 / 10 : ℝ)) : GoodPair k F P ρ := by
  classical
  obtain ⟨hP, hF, -⟩ := mem_host.1 hPh
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hcov : ∀ i u v, (sGraph P ρ i).Adj u v → ¬(leaveGraph P).Adj u v := by
    intro i u v h h'
    obtain ⟨-, j, hj⟩ := sGraph_adj.1 h
    exact h'.2 _ hj ⟨by simp, by simp⟩
  intro i
  refine ⟨fun u v h h' => ?_, ⟨fun S T => ?_, fun u v huv => ?_, fun u v => ?_⟩⟩
  · rcases h' with h' | h' | ⟨i', hi, h'⟩
    · exact hcov i u v h (hF h')
    · exact hcov i u v h h'.1
    · obtain ⟨-, j, hj⟩ := sGraph_adj.1 h
      obtain ⟨-, j', hj'⟩ := sGraph_adj.1 h'
      exact hi (Prod.ext_iff.1 (ρ.injective (third_unique hP (mem_rot.1 hj) (mem_rot.1 hj')))).1.symm
  · -- rectangles
    rw [one_mul]
    set S' : Finset V := S.map (.subtype _) with hS'
    set T' : Finset V := T.map (.subtype _) with hT'
    have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    set N : ℝ := (Fintype.card V : ℝ) with hNd
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hcardO : (Fintype.card (Outside (pts ρ)) : ℝ) = N - 3 * k := by
      have h1 : (pts ρ).card = 3 * k := by rw [pts, card_map, card_univ]; simp
      rw [card_outside, h1, Nat.cast_sub (by omega)]; push_cast; rfl
    set N' : ℝ := (Fintype.card (Outside (pts ρ)) : ℝ) with hN'
    have hN'0 : N / 2 < N' := by
      have : (6 * k : ℝ) < N := by rw [hNd]; exact_mod_cast hN
      linarith
    have hc1 : (S'.card : ℝ) = S.card := by rw [hS', card_map]
    have hc2 : (T'.card : ℝ) = T.card := by rw [hT', card_map]
    set r := √((S.card : ℝ) * T.card) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hst : (S.card : ℝ) * T.card = r * r := (Real.mul_self_sqrt (by positivity)).symm
    have hrN : r ≤ N' := by
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      have f1 : (S.card : ℝ) ≤ N' := by rw [hN']; exact_mod_cast card_le_univ S
      have f2 : (T.card : ℝ) ≤ N' := by rw [hN']; exact_mod_cast card_le_univ T
      rw [sq]; gcongr
    -- the random part
    have e1 : edgesIn (sGraph P ρ i) S T = ∑ u ∈ S', ∑ v ∈ T', Xm P (fun j => (i, j)) ρ u v +
        k * ∑ u ∈ S', ∑ v ∈ T', Qmean P u v := by
      rw [edgesIn, hS', hT', mul_sum, ← sum_add_distrib, sum_map]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum, ← sum_add_distrib, sum_map]
      refine sum_congr rfl fun v _ => ?_
      rw [adj_sGraph hP, Xm, Matrix.sum_apply]
      simp only [Ym, Matrix.sub_apply, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, Function.Embedding.subtype_apply]
      ring
    have e2 := rect_le_norm (Xm P (fun j => (i, j)) ρ) S' T'
    have e3 := rect_Qmean hP hΔ (by omega) S' T'
    rw [hc1, hc2, ← hr, ← hNd] at e3
    rw [hc1, hc2, ← hr] at e2
    have e4 : ‖Xm P (fun j => (i, j)) ρ‖ ≤ lam := by
      by_contra h
      exact hx (Or.inl ⟨i, not_le.1 h⟩)
    have e5 : |k * ((S.card : ℝ) * T.card / N) - k / N' * (S.card * T.card)| ≤ k / N * (3 * k) * r := by
      have hN'p : 0 < N' := by linarith
      have e6 : k * ((S.card : ℝ) * T.card / N) - k / N' * (S.card * T.card) =
          -(k / N * (3 * k) * (r * r / N')) := by
        rw [hst]; field_simp; rw [hcardO]; ring
      rw [e6, abs_neg, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ hN'p]
      exact mul_le_mul_of_nonneg_left hrN hr0
    have e7 : edgesIn (sGraph P ρ i) S T - k / N' * (S.card * T.card) =
        ∑ u ∈ S', ∑ v ∈ T', Xm P (fun j => (i, j)) ρ u v +
        k * (∑ u ∈ S', ∑ v ∈ T', Qmean P u v - (S.card : ℝ) * T.card / N) +
        (k * ((S.card : ℝ) * T.card / N) - k / N' * (S.card * T.card)) := by rw [e1]; ring
    rw [e7]
    have e8 : |(k : ℝ) * (∑ u ∈ S', ∑ v ∈ T', Qmean P u v - (S.card : ℝ) * T.card / N)| ≤
        k * ((Δ + 1) / N * r) := by
      rw [abs_mul, abs_of_nonneg hk0]; exact mul_le_mul_of_nonneg_left e3 hk0
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add e2 e8)) e5).trans ?_)
    calc _ ≤ lam * r + k * ((Δ + 1) / N * r) + k / N * (3 * k) * r := by gcongr
      _ = (lam + k / N * (Δ + 1 + 3 * k)) * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrect hr0
  · rw [one_mul]
    refine le_trans ?_ hrow
    have h1 : ((nbh (sGraph P ρ i) u ∩ nbh (sGraph P ρ i) v).card : ℝ) ≤ (3 * q : ℕ) := by
      exact_mod_cast rows_le hP hx i i u v (Or.inl huv)
    push_cast at h1
    linarith
  · rw [one_mul]
    refine le_trans ?_ hrow
    have hsub : nbh (sGraph P ρ i) u ∩ nbh (others F P ρ i) v ⊆
        ((nbh (sGraph P ρ i) u).filter fun w : Outside (pts ρ) => (leaveGraph P).Adj (v : V) w) ∪
          (univ.erase i).biUnion fun i' => nbh (sGraph P ρ i) u ∩ nbh (sGraph P ρ i') v := by
      intro w hw
      obtain ⟨h1, h2⟩ := mem_inter.1 hw
      rw [mem_union, mem_filter, mem_biUnion]
      rcases mem_nbh.1 h2 with h | h | ⟨i', hi, h⟩
      · exact Or.inl ⟨h1, hF h⟩
      · exact Or.inl ⟨h1, h.1⟩
      · exact Or.inr ⟨i', mem_erase.2 ⟨hi, mem_univ _⟩, mem_inter.2 ⟨h1, mem_nbh.2 h⟩⟩
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      (fixed_le hP hx i u v) (card_biUnion_le_card_mul _ _ (3 * q) fun i' hi' =>
        rows_le hP hx i i' u v (Or.inr (mem_erase.1 hi').1.symm))))
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h1
    have h2 : ((nbh (sGraph P ρ i) u ∩ nbh (others F P ρ i) v).card : ℝ) ≤ (7 * q : ℕ) := by
      exact_mod_cast h1.trans (by omega)
    push_cast at h2
    exact h2

end Rows

/-- **The probability of the exceptional events for goodness.** -/
theorem badG_tail [Nonempty V] (hP : IsPacking P) {Δ : ℕ} (hΔ : ∀ v, (nbh (leaveGraph P) v).card ≤ Δ)
    (q s : ℕ) {lam : ℝ} (hl : 0 < lam) : Pr (fun x : Fin 3 × Fin k → V => BadG P k q lam x) ≤
      3 * (Fintype.card V * 2 ^ (2 * 2 ^ s) * (k ^ 2 ^ s * (2 ^ s) ^ (2 * 2 ^ s) : ℕ) / lam ^ (2 * 2 ^ s)) +
        (3 * (Fintype.card V : ℝ) ^ 2 * (k * (Δ / Fintype.card V)) ^ q +
          (Fintype.card V : ℝ) ^ 2 * ((3 * k : ℝ) ^ 2 * (1 / Fintype.card V)) ^ q) := by
  classical
  unfold BadG
  refine (pr_or _ _).trans (add_le_add ?_ ((pr_or _ _).trans (add_le_add ?_ ?_)))
  · have h := pr_exists (V := V) (univ : Finset (Fin 3)) (fun i (x : Fin 3 × Fin k → V) =>
      lam < ‖Xm P (fun j => (i, j)) x‖) fun i _ => norm_tail (V := V) hP (s := s)
        (β := fun j : Fin k => (i, j)) (fun _ _ h => (Prod.ext_iff.1 h).2) hl
    rw [card_univ, Fintype.card_fin] at h
    refine (pr_mono fun x ⟨i, hi⟩ => ⟨i, mem_univ _, hi⟩).trans (h.trans (le_of_eq ?_))
    push_cast; ring
  · have h := pr_exists (V := V) (univ : Finset (Fin 3 × V × V)) (fun p (x : Fin 3 × Fin k → V) =>
      ∃ J ∈ ((univ : Finset (Fin k)).map ⟨fun j => (p.1, j), fun _ _ h =>
        (Prod.ext_iff.1 h).2⟩).powersetCard q,
          ∀ a ∈ J, ∃ w ∈ nbh (leaveGraph P) p.2.2, ({x a, p.2.1, w} : Finset V) ∈ P)
      (b := ((k : ℝ) * (Δ / Fintype.card V)) ^ q) fun p _ =>
        (fixed_tail (V := V) hP _ p.2.1 (nbh (leaveGraph P) p.2.2) (hΔ _) q).trans
          (le_of_eq (by rw [card_map, card_univ, Fintype.card_fin]))
    refine (pr_mono fun x ⟨p, hp⟩ => ⟨p, mem_univ _, hp⟩).trans (h.trans (le_of_eq ?_))
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  · have h := pr_exists (V := V) (univ : Finset (V × V)) (fun p (x : Fin 3 × Fin k → V) =>
      ∃ S ∈ (univ : Finset ((Fin 3 × Fin k) × (Fin 3 × Fin k))).powersetCard q, IsDisj S ∧
        ∀ a ∈ S, Wit P p.1 p.2 (x a.1) (x a.2)) fun p _ => wit_tail (V := V) hP p.1 p.2 q
    refine (pr_mono fun x ⟨p, hp⟩ => ⟨p, mem_univ _, hp⟩).trans (h.trans (le_of_eq ?_))
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast; ring

end Good

/-! ### Lemma 7.10 -/

section Final

/-- Sampling without replacement: at most twice the probability with replacement. -/
lemma emb_le {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] {E : (ι → V) → Prop}
    {p : ℝ} (hE : Pr E ≤ p) (hN : 2 * (Fintype.card ι : ℝ) ^ 2 ≤ Fintype.card V) (hN0 : 0 < Fintype.card V)
    [DecidablePred fun ρ : ι ↪ V => E ρ] :
    ((univ.filter fun ρ : ι ↪ V => E ρ).card : ℝ) ≤ 2 * p * Fintype.card (ι ↪ V) := by
  classical
  have hNp : (0 : ℝ) < Fintype.card V := by exact_mod_cast hN0
  set n := Fintype.card ι with hn
  set N := Fintype.card V with hNd
  have h1 : ((univ.filter fun ρ : ι ↪ V => E ρ).card : ℝ) ≤ p * (N : ℝ) ^ n := by
    have h2 : (univ.filter fun ρ : ι ↪ V => E ρ).card ≤ (univ.filter E).card :=
      card_le_card_of_injOn (fun ρ => (ρ : ι → V)) (fun ρ hρ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hρ).2⟩)
        fun ρ _ ρ' _ h => DFunLike.coe_injective h
    have h3 : ((univ.filter E).card : ℝ) ≤ p * (N : ℝ) ^ n := by
      have h4 := hE
      unfold Pr at h4
      rw [Fintype.card_fun, ← hn, ← hNd, div_le_iff₀ (by push_cast; positivity)] at h4
      push_cast at h4
      convert h4
    exact le_trans (by exact_mod_cast h2) h3
  have hnN : (n : ℝ) ≤ N := by
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h]; norm_num
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    nlinarith
  have h5 : (N : ℝ) ^ n / 2 ≤ Fintype.card (ι ↪ V) := by
    rw [Fintype.card_embedding_eq, ← hn, ← hNd]
    have h6 := Nat.pow_sub_le_descFactorial N n
    have hnN' : n ≤ N := by exact_mod_cast hnN
    have h7 : ((N : ℝ) - n) ^ n ≤ (N.descFactorial n : ℝ) := by
      refine le_trans ?_ (by exact_mod_cast h6 : ((N + 1 - n : ℕ) : ℝ) ^ n ≤ N.descFactorial n)
      refine pow_le_pow_left₀ (by linarith) ?_ n
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    refine le_trans ?_ h7
    have h8 : (N : ℝ) - n = N * (1 + -(n / N)) := by field_simp; ring
    have h9 := one_add_mul_le_pow (a := -((n : ℝ) / N)) (by
      have : (n : ℝ) / N ≤ 1 := by rw [div_le_one hNp]; exact hnN
      linarith) n
    rw [h8, mul_pow]
    have h10 : (n : ℝ) * (n / N) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hNp, ← sq]; linarith
    have h11 : 1 / 2 ≤ (1 + -((n : ℝ) / N)) ^ n := by linarith
    calc (N : ℝ) ^ n / 2 = (N : ℝ) ^ n * (1 / 2) := by ring
      _ ≤ _ := by gcongr
  have hp0 : 0 ≤ p := (pr_nonneg E).trans hE
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Lemma 7.10.** Let `0 < κ ≤ 1/200` and `k ≍ N^κ`, assume (7.1), and suppose that `deg_F = f₀` and `d = d₀`
outside a set of at most `c k²` points. Let `ρ` be a uniformly random sequence of `3 k` distinct points. Then
uniformly over all `P ∈ Ω(F, d)` the pair `(P, ρ)` is admissible and good (7.16) with probability `1 - o(1)`:
for every `ε > 0` and all large `N`, at most the proportion `ε` of the sequences fails. The bound on `N` does not
depend on `F`, `d` or `P`. -/
theorem lemma_7_10 {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) : ∀ ε > (0 : ℝ), ∃ N₀ : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V → ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ)
      (f₀ d₀ : ℕ), Range κ c k (Fintype.card V) → Setting c k F d →
      ((univ.filter fun v => forbDeg F v ≠ f₀ ∨ d v ≠ d₀).card : ℝ) ≤ c * (k : ℝ) ^ 2 →
      ∀ P ∈ host F d, ∀ [DecidablePred fun ρ : Seq3 k V =>
          ¬(Admissible F f₀ d₀ P (pts ρ) ∧ GoodPair k F P ρ)],
        ((univ.filter fun ρ : Seq3 k V => ¬(Admissible F f₀ d₀ P (pts ρ) ∧ GoodPair k F P ρ)).card : ℝ) ≤
          ε * Fintype.card (Seq3 k V) := by
  classical
  intro ε hε
  set R := expo κ with hR
  have hR1 : 1 ≤ R := one_le_expo hκ
  set s := 2 * R with hs
  set q' := 2 ^ s with hq'
  have hq'R : 2 * R ≤ q' := (Nat.lt_two_pow_self).le
  set e := 2 * c + 1 with he
  have he3 : 3 ≤ e := by linarith
  set C₁ : ℝ := 3 * c + 9 * e + 27 + 9 * e ^ 2 + 81 + 27 * e with hC₁
  set C₂ : ℝ := 3 * (2 ^ (2 * q') * (q' : ℝ) ^ (2 * q')) with hC₂
  set C₃ : ℝ := 3 * e ^ 6 + 9 ^ 6 with hC₃
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by have : 0 < q' := by rw [hq']; positivity
                           positivity
  have hC₃0 : 0 < C₃ := by positivity
  obtain ⟨N₀, hN₀⟩ := Range.scale hκ hκ1 hc (max (2 * (C₁ + C₂ + C₃) / ε) (e + 50))
  refine ⟨N₀, ?_⟩
  intro V _ _ hN k F d f₀ d₀ hRg hS hatyp P hPh _
  obtain ⟨hsc, hT⟩ := hN₀ k _ hN hRg
  set t := (k : ℝ) ^ (1 / 20 : ℝ) with ht
  rw [max_le_iff] at hT
  obtain ⟨T1, T2⟩ := hT
  have ht0 := hsc.pos
  have h1t := hsc.one_le
  have hNp := hsc.N_pos
  have hk0 := hsc.k_pos
  have hk1 := hsc.one_le_k
  have hkt := hsc.pow
  obtain ⟨hP, hF, hdeg⟩ := mem_host.1 hPh
  have hNn : 0 < Fintype.card V := by exact_mod_cast hNp
  have : Nonempty V := Fintype.card_pos_iff.1 hNn
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  have hpow : ∀ {a b : ℕ}, a ≤ b → t ^ a ≤ t ^ b := fun h => pow_le_pow_right₀ h1t h
  -- the degrees in `L = F + A`
  set Δ := ⌊e * k⌋₊ with hΔd
  have hΔe : (Δ : ℝ) ≤ e * k := Nat.floor_le (by positivity)
  have hΔ : ∀ v, (nbh (leaveGraph P) v).card ≤ Δ := by
    intro v
    refine Nat.le_floor ?_
    have h1 : nbh (leaveGraph P) v ⊆ nbh F v ∪ nbh (freeLeave F P) v := by
      intro w hw
      rw [mem_union, mem_nbh, mem_nbh]
      by_cases h : F.Adj v w
      · exact Or.inl h
      · exact Or.inr ⟨mem_nbh.1 hw, h⟩
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_nbh_forb, card_nbh_free hPh] at h2
    have h3 : ((nbh (leaveGraph P) v).card : ℝ) ≤ forbDeg F v + d v := by exact_mod_cast h2
    have h4 := hS.forb v
    have h5 := (abs_le.1 (hS.deg v)).2
    rw [he]; nlinarith
  -- admissibility
  have a1 := badA_tail (ι := Fin 3 × Fin k) (F := F) (d := d) (f₀ := f₀) (d₀ := d₀) hP hΔ
    (m := ⌊c * (k : ℝ) ^ 2⌋₊) (Nat.le_floor hatyp)
  have hcard : Fintype.card (Fin 3 × Fin k) = 3 * k := by simp
  have b1 : Pr (fun x : Fin 3 × Fin k → V => BadA F d P f₀ d₀ x) ≤ C₁ / t := by
    refine a1.trans ?_
    rw [hcard, div_le_div_iff₀ hNp ht0]
    have hm : ((⌊c * (k : ℝ) ^ 2⌋₊ : ℕ) : ℝ) ≤ c * (k : ℝ) ^ 2 := Nat.floor_le (by positivity)
    have hk4 : (k : ℝ) ^ 4 * t ≤ N := by
      rw [← hkt, ← pow_mul, ← pow_succ]; exact (hpow (by norm_num)).trans hsc.lo
    have p2 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
    have h1 : ((3 * k : ℕ) : ℝ) * (⌊c * (k : ℝ) ^ 2⌋₊ : ℕ) + ((3 * k : ℕ) : ℝ) ^ 2 * Δ + ((3 * k : ℕ) : ℝ) ^ 3 +
        ((3 * k : ℕ) : ℝ) ^ 2 * (Δ : ℝ) ^ 2 + ((3 * k : ℕ) : ℝ) ^ 4 + ((3 * k : ℕ) : ℝ) ^ 3 * Δ ≤
        C₁ * (k : ℝ) ^ 4 := by
      push_cast
      calc _ ≤ (3 * k : ℝ) * (c * (k : ℝ) ^ 2) + (3 * k : ℝ) ^ 2 * (e * k) + (3 * k : ℝ) ^ 3 +
            (3 * k : ℝ) ^ 2 * (e * k) ^ 2 + (3 * k : ℝ) ^ 4 + (3 * k : ℝ) ^ 3 * (e * k) := by gcongr
        _ = (3 * c + 9 * e + 27) * (k : ℝ) ^ 3 + (9 * e ^ 2 + 81 + 27 * e) * (k : ℝ) ^ 4 := by ring
        _ ≤ (3 * c + 9 * e + 27) * (k : ℝ) ^ 4 + (9 * e ^ 2 + 81 + 27 * e) * (k : ℝ) ^ 4 := by gcongr
        _ = _ := by rw [hC₁]; ring
    calc _ ≤ C₁ * (k : ℝ) ^ 4 * t := mul_le_mul_of_nonneg_right h1 ht0.le
      _ = C₁ * ((k : ℝ) ^ 4 * t) := by ring
      _ ≤ C₁ * N := by gcongr
  -- goodness
  have a2 := badG_tail (V := V) (k := k) hP hΔ 6 s (lam := t ^ 16) (by positivity)
  have b2 : Pr (fun x : Fin 3 × Fin k → V => BadG P k 6 (t ^ 16) x) ≤ (C₂ + C₃) / t := by
    refine a2.trans ?_
    rw [← hq', add_div]
    refine add_le_add ?_ ?_
    · have h1 : N * (k : ℝ) ^ q' / (t ^ 16) ^ (2 * q') ≤ 1 / t := by
        rw [div_le_div_iff₀ (by positivity) ht0, one_mul]
        calc N * (k : ℝ) ^ q' * t ≤ t ^ (20 * R) * (t ^ 20) ^ q' * t := by
              rw [hkt]; gcongr; exact hsc.hi
          _ = t ^ (20 * R + 20 * q' + 1) := by rw [← pow_mul, ← pow_add, ← pow_succ]
          _ ≤ t ^ (16 * (2 * q')) := hpow (by omega)
          _ = _ := by rw [pow_mul]
      calc _ = C₂ * (N * (k : ℝ) ^ q' / (t ^ 16) ^ (2 * q')) := by rw [hC₂]; push_cast; ring
        _ ≤ C₂ * (1 / t) := by gcongr
        _ = _ := by ring
    · have hx : ∀ y : ℝ, 0 ≤ y → N ^ 2 * (y * (k : ℝ) ^ 2 / N) ^ 6 ≤ y ^ 6 / t := by
        intro y hy
        have h1 : N ^ 2 * (y * (k : ℝ) ^ 2 / N) ^ 6 = y ^ 6 * ((k : ℝ) ^ 12 / N ^ 4) := by field_simp
        have h2 : (k : ℝ) ^ 12 / N ^ 4 ≤ 1 / t := by
          rw [div_le_div_iff₀ (by positivity) ht0, one_mul]
          calc (k : ℝ) ^ 12 * t = t ^ 241 := by rw [← hkt]; ring
            _ ≤ t ^ 400 := hpow (by norm_num)
            _ = (t ^ 100) ^ 4 := by rw [← pow_mul]
            _ ≤ N ^ 4 := by gcongr; exact hsc.lo
        rw [h1]
        calc _ ≤ y ^ 6 * (1 / t) := by gcongr
          _ = _ := by ring
      have h3 : (k * (Δ / N) : ℝ) ^ 6 ≤ (e * (k : ℝ) ^ 2 / N) ^ 6 := by
        gcongr
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hNp.le
        calc (k : ℝ) * Δ ≤ k * (e * k) := by gcongr
          _ = _ := by ring
      have h4 : ((3 * k : ℝ) ^ 2 * (1 / N)) = 9 * (k : ℝ) ^ 2 / N := by ring
      rw [h4]
      calc _ ≤ 3 * N ^ 2 * (e * (k : ℝ) ^ 2 / N) ^ 6 + N ^ 2 * (9 * (k : ℝ) ^ 2 / N) ^ 6 := by gcongr
        _ = 3 * (N ^ 2 * (e * (k : ℝ) ^ 2 / N) ^ 6) + N ^ 2 * (9 * (k : ℝ) ^ 2 / N) ^ 6 := by ring
        _ ≤ 3 * (e ^ 6 / t) + 9 ^ 6 / t := add_le_add
            (mul_le_mul_of_nonneg_left (hx e (by linarith)) (by norm_num)) (hx 9 (by norm_num))
        _ = _ := by rw [hC₃]; ring
  -- both
  have b3 : Pr (fun x : Fin 3 × Fin k → V => BadA F d P f₀ d₀ x ∨ BadG P k 6 (t ^ 16) x) ≤ ε / 2 := by
    refine (pr_or _ _).trans ((add_le_add b1 b2).trans ?_)
    rw [← add_div, div_le_iff₀ ht0]
    rw [div_le_iff₀ hε] at T1
    linarith
  have hkN : (k : ℝ) * t ^ 80 ≤ N := hsc.k_mul_le
  have ht50 : 50 ≤ t := by linarith
  have ht8 : t ≤ t ^ 80 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 80 := hpow (by norm_num)
  have hkN' : (k : ℝ) * 50 ≤ N := by nlinarith
  have h6k : 6 * k < Fintype.card V := by
    have : (6 * k : ℝ) < N := by linarith
    rw [hNd] at this
    exact_mod_cast this
  have hk2 : (k : ℝ) ^ 2 * t ≤ N := by
    rw [← hkt, ← pow_mul, ← pow_succ]; exact (hpow (by norm_num)).trans hsc.lo
  have hk2' : (k : ℝ) ^ 2 * t ^ 2 ≤ N := by
    rw [← hkt, ← pow_mul, ← pow_add]; exact (hpow (by norm_num)).trans hsc.lo
  have hsq : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have hemb := emb_le b3 (by rw [hcard]; push_cast; nlinarith) hNn
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hemb
  refine le_trans ?_ hemb
  refine (Nat.cast_le (α := ℝ)).2 (card_le_card fun ρ hρ => ?_)
  rw [mem_filter] at hρ ⊢
  refine ⟨hρ.1, ?_⟩
  by_contra hbad
  push Not at hbad
  refine hρ.2 ⟨admissible_of hPh hbad.1, good_of hPh hbad.2 hΔ h6k ?_ ?_⟩
  · rw [hsc.rpow_row]
    push_cast
    calc (7 * 6 : ℝ) ≤ t ^ 1 := by rw [pow_one]; linarith
      _ ≤ t ^ 14 := hpow (by norm_num)
  · rw [hsc.rpow_rect]
    have h1 : (k : ℝ) / N * (Δ + 1 + 3 * k) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hNp]
      calc (k : ℝ) * (Δ + 1 + 3 * k) ≤ k * (e * k + 1 * k + 3 * k) := by gcongr; linarith
        _ = (e + 4) * (k : ℝ) ^ 2 := by ring
        _ ≤ t * (k : ℝ) ^ 2 := by gcongr; linarith
        _ ≤ N := by linarith
    have h2 : (1 : ℝ) ≤ t ^ 16 := one_le_pow₀ h1t
    calc t ^ 16 + (k : ℝ) / N * (Δ + 1 + 3 * k) ≤ t ^ 16 * 2 := by linarith
      _ ≤ t ^ 16 * t ^ 2 := by gcongr; nlinarith
      _ = t ^ 18 := by ring

end Final

end StsV4.Host

end
