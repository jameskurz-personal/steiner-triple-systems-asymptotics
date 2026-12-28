module

public import StsV4.Partial.Rare

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section
noncomputable section
namespace StsV4.Partial.ManyPaths

open Finset PathFlips Prob.Finite Loop Typical PathCount Filter
open scoped Classical

variable {N l j m : ℕ} {κ : ℝ}

variable {P : Level N l} {x a b : Fin N} {γ : Walk N j}

/-- The part of a packing visible on a prescribed support. -/
def Agree (P Q : Level N l) (S : Graph N) : Prop :=
  (∀ e ∈ S, (∃ t ∈ P.val, e.val ⊆ t) ↔ ∃ t ∈ Q.val, e.val ⊆ t) ∧
  ∀ t, (∃ e ∈ S, e.val ⊆ t) → edges t ⊆ S → (t ∈ P.val ↔ t ∈ Q.val)

lemma Agree.symm {Q : Level N l} {S : Graph N} (h : Agree P Q S) : Agree Q P S :=
  ⟨fun e he => (h.1 e he).symm,fun t ht hs => (h.2 t ht hs).symm⟩

lemma agree_toggle (v : Valid P x a b γ) {S : Graph N} (hd : Disjoint S (supp x a γ)) :
    Agree P (toggle v) S := by
  refine ⟨fun _ he => (off_support v (disjoint_left.mp hd he)).symm,?_⟩
  rintro t ⟨e,he,ht⟩ _
  have no : t ∉ family x γ ∪ family x (rev a γ) :=
    fun h => disjoint_left.mp hd he (mem_biUnion.mpr ⟨t,h,edges_mem.mpr ht⟩)
  change t ∈ P.val ↔ t ∈ rest P x γ ∪ family x (rev a γ)
  exact ⟨fun h => mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,fun e => no (mem_union_left _ e)⟩),
    fun h => (mem_union.mp h).elim (fun u => (Finset.mem_sdiff.mp u).1)
      (fun u => (no (mem_union_right _ u)).elim)⟩

lemma Agree.cover {Q : Level N l} {S : Graph N} (h : Agree P Q S)
    (ha : x ≠ a) (he : pair x a ha ∈ S) :
    covered P.val x a ↔ covered Q.val x a := by
  simpa [pair,insert_subset_iff,covered] using h.1 _ he

lemma agree_valid {Q : Level N l} {S : Graph N} (h : Agree P Q S) (hj : 0 < j)
    (hs : supp x a γ ⊆ S) (v : Valid P x a b γ) : Valid Q x a b γ := by
  have sub (t) (ht : t ∈ family x γ ∪ family x (rev a γ)) :
      edges t ⊆ S := fun _ he => hs (mem_biUnion.mpr ⟨t,ht,he⟩)
  have plus (i : Fin j) : edges {x,(γ i).1,prev a γ i} ⊆ S := by
    have u := sub _ (mem_union_right _ (mem_image.mpr ⟨i.rev,mem_univ _,rfl⟩))
    simpa only [block,rev,Fin.rev_rev] using u
  refine ⟨v.1,v.2.1,?_,?_,?_⟩
  · apply mt (h.cover v.1.1 _).mpr v.2.2.1
    apply plus ⟨0,hj⟩
    simp [edges_mem,pair,insert_subset_iff,prev]
  · intro t ht
    have s := sub t (mem_union_left _ ht)
    have he : 0 < (edges t).card := by
      rw [edges,pairs_in _ (P.property.1.1 _ (v.2.2.2.1 ht))]
      decide
    obtain ⟨e,he⟩ := card_pos.mp he
    exact (h.2 _ ⟨_,s he,edges_mem.mp he⟩ s).mp (v.2.2.2.1 ht)
  · intro i
    apply mt (h.cover (v.1.odd_prev i i) _).mpr (v.2.2.2.2 i)
    apply plus i
    simp [edges_mem,pair]

def slice (P : Level N l) (x a b : Fin N) (j : ℕ) (S : Graph N) :=
  selectedWalks P x a b j fun γ => supp x a γ = S

lemma slice_mem {S : Graph N} :
    γ ∈ slice P x a b j S ↔ Valid P x a b γ ∧ supp x a γ = S := by
  simp [slice,selectedWalks,W]

lemma slice_congr {Q : Level N l} {S : Graph N} (h : Agree P Q S) (hj : 0 < j)
    (x a b : Fin N) : slice P x a b j S = slice Q x a b j S := by
  ext γ
  rw [slice_mem,slice_mem]
  exact ⟨fun ⟨v,e⟩ => ⟨agree_valid h hj e.subset v,e⟩,
    fun ⟨v,e⟩ => ⟨agree_valid h.symm hj e.subset v,e⟩⟩

def fibre (l j : ℕ) (x a b : Fin N) (S : Graph N) :=
  (univ : Finset (Level N l)).sigma fun P => slice P x a b j S

variable {S : Graph N}

lemma fibre_mem {z : Σ _ : Level N l, Walk N j} :
    z ∈ fibre l j x a b S ↔ Valid z.1 x a b z.2 ∧ supp x a z.2 = S := by
  simp [fibre,slice_mem]

def turn (z : Σ _ : Level N l, Walk N j) (h : z ∈ fibre l j x a b S) :
    Σ _ : Level N l, Walk N j :=
  ⟨toggle (fibre_mem.mp h).1,rev a z.2⟩

lemma turn_mem (z : Σ _ : Level N l, Walk N j) (h : z ∈ fibre l j x a b S) :
    turn z h ∈ fibre l j x b a S := by
  obtain ⟨v,e⟩ := fibre_mem.mp h
  refine fibre_mem.mpr ⟨v.reverse,?_⟩
  change supp x b (rev a z.2) = S
  rw [← v.2.1,supp_rev,e]

lemma turn_back (z : Σ _ : Level N l, Walk N j) (h : z ∈ fibre l j x a b S) :
    turn _ (turn_mem z h) = z := by
  obtain ⟨P,γ⟩ := z
  let v := (fibre_mem.mp h).1
  change (⟨toggle v.reverse,rev b (rev a γ)⟩ : Σ _ : Level N l, Walk N j) = ⟨P,γ⟩
  rw [toggle_twice,← v.2.1,rev_rev]

def signed (P : Level N l) (x a b : Fin N) (j : ℕ) (S : Graph N) :=
  ((slice P x a b j S).card : ℝ) - (slice P x b a j S).card

/-- Cancellation on one support fibre, with an arbitrary invariant test. -/
theorem balance (x a b : Fin N) (j : ℕ) (S : Graph N) (f : Level N l → ℝ)
    (hf : ∀ P γ, ∀ v : Valid P x a b (j := j) γ, supp x a γ = S → f P = f (toggle v)) :
    ∑ P, signed P x a b j S * f P = 0 := by
  have e : (∑ z ∈ fibre l j x a b S, f z.1) = ∑ z ∈ fibre l j x b a S, f z.1 :=
    sum_bij' turn turn turn_mem turn_mem turn_back turn_back
      (fun z hz => hf _ _ (fibre_mem.mp hz).1 (fibre_mem.mp hz).2)
  simp only [fibre,sum_sigma,sum_const,nsmul_eq_mul] at e
  simp only [signed,sub_mul,sum_sub_distrib,e,sub_self]

variable {ι : Type} [Fintype ι]

def Isolated (F : Graph N) (R : ι → Graph N) (i : ι) :=
  Disjoint F (R i) ∧ ∀ k, k ≠ i → Disjoint (R k) (R i)

def LocalTest (F : Graph N) (f : Level N l → ℝ) :=
  ∀ P Q, Agree P Q F → f P = f Q

lemma local_ind (F : Graph N) (l : ℕ) : LocalTest F (Rare.ind (l := l) F) := by
  intro P Q h
  have e : Free P.val F ↔ Free Q.val F :=
    ⟨fun u e he => mt (h.1 _ he).mpr (u e he), fun u e he => mt (h.1 _ he).mp (u e he)⟩
  simp only [Rare.ind,e]

lemma isolated_cancel (hj : 0 < j) (x a b : ι → Fin N)
    {F : Graph N} {f : Level N l → ℝ} (hf : LocalTest F f)
    (R : ι → Graph N) (i : ι) (hi : Isolated F R i) :
    ∑ P, f P * ∏ k, signed P (x k) (a k) (b k) j (R k) = 0 := by
  let g (P : Level N l) (k : ι) := signed P (x k) (a k) (b k) j (R k)
  let w (P : Level N l) := f P * ∏ k ∈ univ.erase i, g P k
  have eq (P : Level N l) : f P * ∏ k, g P k = g P i * w P := by
    unfold w
    rw [← mul_prod_erase _ _ (mem_univ i),mul_left_comm]
  change ∑ P, f P * ∏ k, g P k = 0
  simp_rw [eq]
  apply balance
  intro P γ v hs
  unfold w
  rw [hf P (toggle v) (agree_toggle v (hs.symm ▸ hi.1))]
  congr 1
  apply prod_congr rfl
  intro k hk
  have h := agree_toggle v (S := R k) (by rw [hs]; exact hi.2 k (mem_erase.mp hk).1)
  simp only [g,signed,slice_congr h hj]

def raw (P : Level N l) (x a b : Fin N) (j : ℕ) :=
  ((W P x a b j).card : ℝ) - (W P x b a j).card

lemma slice_sum (P : Level N l) (x a b : Fin N) (j : ℕ) :
    ∑ S, ((slice P x a b j S).card : ℝ) = (W P x a b j).card := by
  have h := sum_fiberwise (W P x a b j) (supp x a) (fun _ => (1 : ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  unfold slice selectedWalks
  convert h using 1
  congr!

/-- Exact signed-system reduction. All terms with an isolated path vanish on the full level.
The test may include any free-edge indicators and untouched differences supported on F. -/
theorem toggle_cancellation (hj : 0 < j) (x a b : ι → Fin N)
    {F : Graph N} {f : Level N l → ℝ} (hf : LocalTest F f) :
    (∑ P, f P * ∏ i, raw P (x i) (a i) (b i) j) =
    ∑ R : ι → Graph N with ∀ i, ¬ Isolated F R i,
      ∑ P, f P * ∏ i, signed P (x i) (a i) (b i) j (R i) := by
  have e (P : Level N l) (k : ι) : raw P (x k) (a k) (b k) j =
      ∑ S, signed P (x k) (a k) (b k) j S := by
    simp only [signed,sum_sub_distrib,slice_sum,raw]
  simp_rw [e,Fintype.prod_sum (κ := fun _ => Graph N),mul_sum]
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro R _
  split
  · rfl
  rename_i h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact isolated_cancel hj x a b hf R i hi

/-- The normalized one-path replacement, including the error on the typical event. -/
theorem replacement {δ : ℝ} (acc : Accurate P j δ) (ha : x ≠ a) (hb : x ≠ b)
    (hj : 0 < j) (hl : 0 < Λ N l j) (hd : 0 ≤ δ) :
    |(A P x a - A P x b) - raw P x a b j / Λ N l j| ≤ δ*(A P x a + A P x b) := by
  have safe_eq (u v : Fin N) : Rare.safe ∅ P x u v j = W P x u v j := by
    ext γ
    simp [Rare.safe_mem,W,Free]
  simpa [Rare.gap,Rare.flow,Rare.ind,Free,safe_eq,raw,sub_div] using
    Rare.gap_bound (F := ∅) acc ha hb (by simp) (by simp) hj hl hd

/-- Normalized joint leave indicator. -/
def hat (P : Level N l) (F : Graph N) :=
  ∏ e ∈ F, (1 + theta (density N l) P e)

lemma hat_mean (l : ℕ) (F : Graph N) : uExp (fun P : Level N l => hat P F) = rho l F := by
  simp only [hat,product_leave,rho,prob,uProb,uExp,← sum_filter,sum_const,nsmul_eq_mul,inv_pow]
  ring

abbrev Tests (N : ℕ) := Finset (Pair N × Pair N)

def separated (F : Graph N) (D : Tests N) :=
  ∀ d ∈ D, d.1 ∉ F ∧ d.2 ∉ F ∧ ∀ c ∈ D, c ≠ d →
    d.1 ≠ c.1 ∧ d.1 ≠ c.2 ∧ d.2 ≠ c.1 ∧ d.2 ≠ c.2

def diffMean (l : ℕ) (F : Graph N) (D : Tests N) :=
  uExp fun P : Level N l => hat P F *
    ∏ d ∈ D, (leave d.1 P - leave d.2 P) / density N l

lemma diff_insert {D : Tests N} {d : Pair N × Pair N} (l : ℕ) (hd : d ∉ D)
    {F : Graph N} (h : separated F (insert d D)) :
    diffMean l F (insert d D) =
    diffMean l (insert d.1 F) D - diffMean l (insert d.2 F) D := by
  have e := h d (mem_insert_self ..)
  unfold diffMean uExp
  rw [← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro P _
  simp only [prod_insert hd,hat,prod_insert e.1,prod_insert e.2.1]
  unfold theta
  ring

/-- A uniform bound from the rare-subgraph law, without restrictions on common vertices. -/
lemma difference_bound {t : ℝ}
    (law : ∀ G : Graph N, G.card ≤ m → |rho l G - 1| ≤ t)
    (D : Tests N) (F : Graph N) (h : separated F D) (hc : F.card + D.card ≤ m) :
    |diffMean l F D - (if D = ∅ then 1 else 0)| ≤ 2^D.card * t := by
  induction D using Finset.induction_on generalizing F with
  | empty =>
    simp only [card_empty,add_zero] at hc
    simpa [diffMean,hat_mean] using law F hc
  | @insert d D hd ih =>
    rw [card_insert_of_notMem hd] at hc
    have aux (e : Pair N) (he : e = d.1 ∨ e = d.2) :
        |diffMean l (insert e F) D - (if D = ∅ then 1 else 0)| ≤ 2^D.card*t := by
      apply ih
      · intro c ch
        obtain ⟨a,b,k⟩ := h c (mem_insert_of_mem ch)
        have n := k d (mem_insert_self ..) (by rintro rfl; contradiction)
        exact ⟨by simp only [mem_insert]; grind,by simp only [mem_insert]; grind,
          fun z hz => k z (mem_insert_of_mem hz)⟩
      have := card_insert_le e F
      omega
    rw [diff_insert l hd h,ite_eq_right (insert_nonempty d D).ne_empty,sub_zero,card_insert_of_notMem hd,pow_succ]
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (aux _ (.inl rfl)),abs_le.mp (aux _ (.inr rfl))]

theorem many_paths_basic (hk : 0 < κ) (ku : κ < 1) (m : ℕ) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l, Dense N l κ →
      ∀ D : Tests N, D.Nonempty → ∀ F, separated F D → F.card + D.card ≤ m →
        |diffMean l F D| ≤ C * ε N κ := by
  obtain ⟨C,N₀,hC,h⟩ := Rare.rare_subgraphs hk ku m
  refine ⟨2^m*C,N₀,fun N hn l d D hD F hs hc => ?_⟩
  have a := difference_bound (h N hn l d).2 D F hs hc
  rw [ite_eq_right hD.ne_empty,sub_zero] at a
  rw [mul_assoc]
  exact a.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
    (by unfold ε; positivity))

/-- Proposition 3.12 in the range in which its exponent is at most one. -/
theorem many_paths_short (hk : 0 < κ) (ku : κ < 1) (m : ℕ) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l, Dense N l κ →
      ∀ D : Tests N, D.Nonempty → D.card ≤ 8*(steps κ+1) →
      ∀ F, separated F D → F.card + D.card ≤ m →
        |diffMean l F D| ≤ C * ε N κ ^ ((D.card : ℝ)/(8*(steps κ+1:ℝ))) := by
  obtain ⟨C,N₀,h⟩ := many_paths_basic hk ku m
  refine ⟨|C|,max N₀ 1,fun N hn l d D hD hd F hs hc => ?_⟩
  have n : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have u : ε N κ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos n (by linarith)
  have p : 0 ≤ ε N κ := by unfold ε; positivity
  apply (h N (by omega) l d D hD F hs hc).trans
  apply mul_le_mul (le_abs_self _) _ p (abs_nonneg _)
  nth_rw 1 [← Real.rpow_one (ε N κ)]
  apply Real.rpow_le_rpow_of_exponent_ge (by unfold ε; positivity) u
  rw [div_le_one (by positivity)]
  exact_mod_cast hd

lemma support_size (s : Simple x a γ) : (supp x a γ).card ≤ 4*j+1 := by
  let R := (family x γ).biUnion edges
  let f (i : Fin j) := pair (γ i).1 (prev a γ i) (s.odd_prev i i)
  have hR : R.card ≤ 3*j := by
    apply card_biUnion_le.trans
    have e (t) (ht : t ∈ family x γ) : (edges t).card = 3 := pairs_in t (s.pack.1 _ ht)
    rw [sum_congr rfl e,sum_const,s.card]
    simp [mul_comm]
  have old (i : Fin j) : edges (block x γ i) ⊆ R := fun e he =>
    mem_biUnion.mpr ⟨_,mem_image.mpr ⟨i,mem_univ _,rfl⟩,he⟩
  have sub : supp x a γ ⊆ insert (pair x a s.1) (R ∪ univ.image f) := by
    intro e he
    obtain ⟨t,ht,h⟩ := mem_biUnion.mp he
    rcases mem_union.mp ht with t₀|t₁
    · exact mem_insert_of_mem (mem_union_left _ (mem_biUnion.mpr ⟨t,t₀,h⟩))
    obtain ⟨i,_,rfl⟩ := mem_image.mp t₁
    have hp : x ≠ prev a γ i.rev := by
      rw [prev]
      split
      · exact (s.2.1 _).2.1
      exact s.1
    change e ∈ edges (Leading.tri x (γ i.rev).1 (prev a γ i.rev)) at h
    rw [Leading.tri_edges (s.2.1 _).1 hp (s.odd_prev i.rev i.rev)] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact mem_insert_of_mem (mem_union_left _ (old i.rev
        (by simp [edges_mem,block,pair,insert_subset_iff])))
    · by_cases h0 : 0 < i.rev.val
      · let k : Fin j := ⟨i.rev.val-1,by omega⟩
        have eq : prev a γ i.rev = (γ k).2 := dite_eq_left h0
        exact mem_insert_of_mem (mem_union_left _ (old k
          (by simp [edges_mem,block,pair,eq,insert_subset_iff])))
      have eq : prev a γ i.rev = a := dite_eq_right h0
      exact mem_insert.mpr (.inl (Subtype.ext (by simp [pair,eq])))
    exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨i.rev,mem_univ _,rfl⟩))
  apply (card_le_card sub).trans
  apply (card_insert_le ..).trans
  have h : (univ.image f).card ≤ j := by simpa using (card_image_le (s := univ) (f := f))
  have := card_union_le R (univ.image f)
  omega

section Conflicts

variable (F : Graph N) (R B : ι → Graph N)

/-- A path pays if a non-special pair hits the fixed data or a previously exposed path. -/
def payers (before : ι → ι → Prop) : Finset ι :=
  univ.filter fun i => ∃ e ∈ R i, e ∉ B i ∧
    (e ∈ F ∨ ∃ k, k ≠ i ∧ (e ∈ B k ∨ before k i ∧ e ∈ R k))

def exceptional : Finset ι :=
  univ.filter fun i => ∃ e ∈ B i, e ∈ F ∨ ∃ k, k ≠ i ∧ e ∈ B k

lemma exceptional_mem (i : ι) :
    i ∈ exceptional F B ↔ ∃ e ∈ B i, e ∈ F ∨ ∃ k, k ≠ i ∧ e ∈ B k := by
  simp [exceptional]

lemma payers_mem (before : ι → ι → Prop) (i : ι) :
    i ∈ payers F R B before ↔ ∃ e ∈ R i, e ∉ B i ∧
    (e ∈ F ∨ ∃ k, k ≠ i ∧ (e ∈ B k ∨ before k i ∧ e ∈ R k)) := by
  simp [payers]

/-- Two opposite exposure orders replace the choice of a rooted spanning forest.
Any service through a special pair is charged to a payer in *both* orders. -/
theorem payer_count (conflict : ∀ i, ¬ Isolated F R i)
    (cap : ∀ i, (R i).card ≤ 4*j+1) (before : ι → ι → Prop)
    (total : ∀ i k, i ≠ k → before i k ∨ before k i) :
    Fintype.card ι ≤ (4*j+4) * max (payers F R B before).card
      (payers F R B (flip before)).card + (exceptional F B).card := by
  let A := payers F R B before
  let Z := payers F R B (flip before)
  let D := exceptional F B
  let T := A.biUnion R
  let L := univ \ (D ∪ (A ∪ Z))
  have witness (i) (hi : i ∈ L) : ∃ e ∈ T, e ∈ B i := by
    have h := (mem_sdiff.mp hi).2
    simp only [mem_union,not_or] at h
    have sp (e) (he : e ∈ B i) (hf : e ∈ F ∨ ∃ k, k ≠ i ∧ e ∈ B k) : False :=
      h.1 ((exceptional_mem F B i).mpr ⟨e,he,hf⟩)
    have free : Disjoint F (R i) := by
      apply disjoint_left.mpr
      intro e hf he
      by_cases s : e ∈ B i
      · exact sp e s (.inl hf)
      exact h.2.1 ((payers_mem F R B before i).mpr ⟨e,he,s,.inl hf⟩)
    have u : ¬ ∀ k, k ≠ i → Disjoint (R k) (R i) := fun g => conflict i ⟨free,g⟩
    push Not at u
    obtain ⟨k,ki,d⟩ := u
    obtain ⟨e,ek,ei⟩ := not_disjoint_iff.mp d
    by_cases s : e ∈ B i
    · have a : k ∈ A := (payers_mem F R B before k).mpr
        ⟨e,ek,fun v => sp e s (.inr ⟨k,ki,v⟩),.inr ⟨i,ki.symm,.inl s⟩⟩
      exact ⟨e,mem_biUnion.mpr ⟨k,a,ek⟩,s⟩
    rcases total k i ki with g|g
    · exact (h.2.1 ((payers_mem F R B before i).mpr
        ⟨e,ei,s,.inr ⟨k,ki,.inr ⟨g,ek⟩⟩⟩)).elim
    exact (h.2.2 ((payers_mem F R B (flip before) i).mpr
      ⟨e,ei,s,.inr ⟨k,ki,.inr ⟨g,ek⟩⟩⟩)).elim
  have e : L.card ≤ T.card := by
    rcases L.eq_empty_or_nonempty with empty|⟨u,hu⟩
    · simp [empty]
    have : Nonempty (Pair N) := ⟨(witness u hu).choose⟩
    choose! f hf hg using witness
    apply card_le_card_of_injOn f (fun i hi => hf i hi)
    intro i hi k hk eq
    by_contra ne
    exact (mem_sdiff.mp hi).2 (mem_union_left _ ((exceptional_mem F B i).mpr
      ⟨f i,hg i hi,.inr ⟨k,Ne.symm ne,eq.symm ▸ hg k hk⟩⟩))
  have tc : T.card ≤ A.card * (4*j+1) := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := A) (fun i _ => cap i)
  have c : L.card + (D ∪ (A ∪ Z)).card = Fintype.card ι := by
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.sub_add_cancel (card_le_univ _)]
  have h₁ := card_union_le D (A ∪ Z)
  have h₂ := card_union_le A Z
  change _ ≤ (4*j+4)*max A.card Z.card+D.card
  have v := Nat.mul_le_mul_left (4*j+1) (le_max_left A.card Z.card)
  rw [Nat.mul_comm A.card] at tc
  rw [show 4*j+4 = 4*j+1+3 by omega,Nat.add_mul]
  omega

end Conflicts

/-- Blocks fully specified by the endpoint labels. -/
def prescribed (P : Level N l) (E : Graph N) :=
  P.val.filter fun t => t ⊆ Leading.vertices E

lemma determined {t : Finset (Fin N)} (ht : t.card = 3) {E : Graph N}
    {e f : Pair N} (he : e ∈ E) (hf : f ∈ E) (hne : e ≠ f)
    (u : e.val ⊆ t) (v : f.val ⊆ t) : t ⊆ Leading.vertices E := by
  have g : ¬f.val ⊆ e.val := fun a => hne (Subtype.ext
    (eq_of_subset_of_card_le a (by rw [e.property,f.property])).symm)
  obtain ⟨z,hz,nh⟩ := not_subset.mp g
  have c : insert z e.val = t := eq_of_subset_of_card_le (insert_subset (v hz) u)
    (by rw [ht,card_insert_of_notMem nh,e.property])
  rw [← c]
  exact insert_subset (mem_biUnion.mpr ⟨_,hf,hz⟩) (fun _ hx => mem_biUnion.mpr ⟨_,he,hx⟩)

lemma unique_block {t u : Finset (Fin N)} (ht : t ∈ P.val) (hu : u ∈ P.val)
    {e : Pair N} (h : e.val ⊆ t) (g : e.val ⊆ u) : t = u := by
  obtain ⟨a,b,ne,rfl⟩ := as_pair e
  simp [pair,insert_subset_iff] at h g
  exact P.property.1.2 t ht u hu a b ne h.1 h.2 g.1 g.2

theorem exceptional_count (P : Level N l) (F : Graph N)
    (start last : ι → Pair N) (T : ι → Finset (Fin N))
    (hs : Function.Injective start) (he : Function.Injective last)
    (sf : ∀ i, start i ∉ F) (ef : ∀ i, last i ∉ F)
    (free : ∀ i, ¬∃ t ∈ P.val, (start i).val ⊆ t)
    (block : ∀ i, T i ∈ P.val) (cover : ∀ i, (last i).val ⊆ T i) :
    (exceptional F (fun i => insert (start i) (edges (T i)))).card ≤
      3 * (prescribed P (F ∪ univ.image last)).card := by
  let E := F ∪ univ.image last
  let S := prescribed P E
  have lE (i) : last i ∈ E := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have sub (i) (hi : i ∈ exceptional F (fun i => insert (start i) (edges (T i)))) :
      T i ∈ S := by
    obtain ⟨e,ei,u⟩ := (exceptional_mem ..).mp hi
    refine mem_filter.mpr ⟨block i,?_⟩
    rcases mem_insert.mp ei with rfl|ei
    · rcases u with f|⟨k,ne,ek⟩
      · exact (sf i f).elim
      rcases mem_insert.mp ek with s|s
      · exact (ne (hs s).symm).elim
      exact (free i ⟨_,block k,edges_mem.mp s⟩).elim
    have a := edges_mem.mp ei
    rcases u with f|⟨k,ne,ek⟩
    · exact determined (P.property.1.1 _ (block i)) (lE i) (mem_union_left _ f)
        (by rintro rfl; exact ef i f) (cover i) a
    rcases mem_insert.mp ek with rfl|ek
    · exact (free k ⟨_,block i,a⟩).elim
    have e := unique_block (block i) (block k) a (edges_mem.mp ek)
    exact determined (P.property.1.1 _ (block i)) (lE i) (lE k)
      (fun h => ne (he h).symm) (cover i) (by rw [e]; exact cover k)
  apply le_trans (b := (S.biUnion edges).card)
  · exact card_le_card_of_injOn last
      (fun i hi => mem_biUnion.mpr ⟨_,sub i hi,edges_mem.mpr (cover i)⟩) he.injOn
  apply card_biUnion_le.trans
  have e (t) (ht : t ∈ S) : (edges t).card = 3 := pairs_in _ (P.property.1.1 _ (mem_filter.mp ht).1)
  rw [sum_congr rfl e,sum_const]
  change S.card • (3:ℕ) ≤ 3*S.card
  simp [mul_comm]

section Exposure

variable {α : Type} [Fintype α] [Nonempty α] [DecidableEq ι]

omit [Nonempty α] in
lemma resample (i : ι) (f : (ι → α) → ℝ) :
    (∑ R, ∑ s, f (Function.update R i s)) = (Fintype.card α : ℝ)* ∑ R, f R := by
  let g (z : (ι → α) × α) : (ι → α) × α := (Function.update z.1 i z.2,z.1 i)
  have inv : Function.Involutive g := by rintro ⟨R,s⟩; simp [g]
  have eq := Equiv.sum_comp (inv.toPerm) (fun z => f z.1)
  change ∑ z, f (g z).1 = ∑ z : (ι → α) × α, f z.1 at eq
  simpa only [Fintype.sum_prod_type,g,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using eq

/-- Successive elimination of the last coordinate gives a product bound for
weights that may depend on any earlier coordinates. -/
theorem exposure (rank : ι → ℕ) (w : ι → (ι → α) → ℝ) (M : ℝ) (hm : 0 ≤ M)
    (pos : ∀ i R, 0 ≤ w i R)
    (past : ∀ i k, i ≠ k → rank i ≤ rank k → ∀ R s, w i (Function.update R k s) = w i R)
    (mass : ∀ i R, ∑ s, w i (Function.update R i s) ≤ M) :
    ∑ R, ∏ i, w i R ≤ M^Fintype.card ι := by
  have p (S : Finset ι) :
      (∑ R, ∏ i ∈ S, w i R) * (Fintype.card α:ℝ)^S.card ≤
      M^S.card * Fintype.card (ι → α) := by
    induction S using Finset.strongInductionOn
    · rename_i S ih
      rcases S.eq_empty_or_nonempty with e|hs
      · simp [e]
      obtain ⟨k,hk,hmax⟩ := exists_max_image S rank hs
      let T := S.erase k
      have h := ih T (erase_ssubset hk)
      have c : S.card = T.card+1 := (card_erase_add_one hk).symm
      have b : (Fintype.card α:ℝ)*(∑ R, ∏ i ∈ S, w i R) ≤ M*∑ R, ∏ i ∈ T, w i R := by
        rw [← resample k (fun R => ∏ i ∈ S, w i R),mul_sum]
        apply sum_le_sum
        intro R _
        have a (s : α) : (∏ i ∈ S, w i (Function.update R k s)) =
            w k (Function.update R k s) * ∏ i ∈ T, w i R := by
          rw [← mul_prod_erase _ _ hk]
          congr 1
          exact prod_congr rfl fun i hi => past i k (mem_erase.mp hi).1
            (hmax _ (mem_of_mem_erase hi)) R s
        simp_rw [a]
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (mass k R) (prod_nonneg fun _ _ => pos _ _)
      rw [c,pow_succ',pow_succ',← mul_assoc,mul_comm _ (Fintype.card α:ℝ)]
      apply (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (Fintype.card α:ℝ)^T.card)).trans
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left h hm
  have h := p univ
  rw [card_univ,Fintype.card_fun,Nat.cast_pow] at h
  exact le_of_mul_le_mul_right h (by positivity)
end Exposure

def capped (j : ℕ) (S : Graph N) := if S.card ≤ 4*j+1 then S else ∅

def targets (j : ℕ) (F : Graph N) (R B : ι → Graph N) (rank : ι → ℕ) (i : ι) :=
  F ∪ univ.biUnion B ∪ ((univ.filter fun k => rank k < rank i).biUnion fun k => capped j (R k))

lemma targets_size (j : ℕ) (F : Graph N) (R B : ι → Graph N) (rank : ι → ℕ) (i : ι)
    (hb : ∀ k, (B k).card ≤ 4) :
    (targets j F R B rank i).card ≤ F.card + Fintype.card ι*4 + Fintype.card ι*(4*j+1) := by
  have c (k) : (capped j (R k)).card ≤ 4*j+1 := by unfold capped; split <;> simp_all
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · apply (card_union_le ..).trans
    apply Nat.add_le_add_left
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := univ) (fun k _ => hb k)
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun k _ => c k)).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_univ _)

def tilt (t : ℝ) (w : ι → Graph N → ℝ) (j : ℕ) (F : Graph N) (B : ι → Graph N)
    (rank : ι → ℕ) (i : ι) (R : ι → Graph N) :=
  w i (R i) * (1 + (∑ e ∈ targets j F R B rank i \ B i,
    if e ∈ R i then 1 else 0) / t)

lemma targets_update [DecidableEq ι] (j : ℕ) (F : Graph N) (R B : ι → Graph N)
    (rank : ι → ℕ) (i k : ι) (h : rank i ≤ rank k) (S : Graph N) :
    targets j F (Function.update R k S) B rank i = targets j F R B rank i := by
  unfold targets
  congr 1
  apply biUnion_congr rfl
  intro z hz
  have ne : z ≠ k := fun e => (not_lt_of_ge h) (e ▸ (mem_filter.mp hz).2)
  rw [Function.update_of_ne ne]

def hitBudget (m j : ℕ) := m + m*4 + m*(4*j+1)

theorem tilted_mass (j : ℕ) (F : Graph N) (B : ι → Graph N) (rank : ι → ℕ)
    (w : ι → Graph N → ℝ) {t M D : ℝ} (ht : 0 < t) (hm : 0 ≤ M) (hd : 0 ≤ D)
    (hf : F.card ≤ m) (hc : Fintype.card ι ≤ m) (hb : ∀ i, (B i).card ≤ 4)
    (pos : ∀ i S, 0 ≤ w i S) (mass : ∀ i, ∑ S, w i S ≤ M)
    (hit : ∀ i e, e ∉ B i → (∑ S : Graph N with e ∈ S, w i S) ≤ D*t) :
    (∑ R, ∏ i, tilt t w j F B rank i R) ≤ (M + hitBudget m j * D)^Fintype.card ι := by
  apply exposure rank _ _ (by positivity)
  · intros
    unfold tilt
    apply mul_nonneg (pos _ _)
    positivity
  · intro i k ne h R S
    rw [tilt,targets_update _ _ _ _ _ _ _ h,Function.update_of_ne ne]
    rfl
  intro i R
  let E := targets j F R B rank i \ B i
  have cap : E.card ≤ hitBudget m j := by
    apply (card_le_card sdiff_subset).trans
    apply (targets_size _ _ _ _ _ _ hb).trans
    unfold hitBudget
    gcongr
  simp only [tilt,targets_update j F R B rank i i le_rfl,Function.update_self,
    mul_add,mul_one,← mul_div_assoc,mul_sum,mul_ite,mul_zero,sum_add_distrib,← sum_div]
  apply add_le_add (mass i)
  rw [sum_comm,div_le_iff₀ ht]
  simp_rw [← sum_filter]
  apply (sum_le_sum (s := E) (fun e he => hit i e (mem_sdiff.mp he).2)).trans
  rw [sum_const,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (by positivity)

lemma tilt_pos {t : ℝ} (ht : 0 < t) {w : ι → Graph N → ℝ} (pos : ∀ i S, 0 ≤ w i S)
    (F : Graph N) (B : ι → Graph N) (j : ℕ) (rank : ι → ℕ) (i : ι) (R : ι → Graph N) :
    0 ≤ tilt t w j F B rank i R := by
  unfold tilt
  exact mul_nonneg (pos _ _) (by positivity)

def order (rank : ι → ℕ) (k i : ι) := rank k < rank i

lemma tilt_bound {t : ℝ} (ht : 0 < t) {w : ι → Graph N → ℝ} (pos : ∀ i S, 0 ≤ w i S)
    (F : Graph N) (R B : ι → Graph N) (cap : ∀ i, (R i).card ≤ 4*j+1)
    (rank : ι → ℕ) :
    (∏ i, w i (R i)) ≤ t^(payers F R B (order rank)).card *
      ∏ i, tilt t w j F B rank i R := by
  let A := payers F R B (order rank)
  have c : t^A.card = ∏ i, if i ∈ A then t else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  rw [c,← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => pos i (R i)) ?_
  intro i _
  let E := targets j F R B rank i \ B i
  let f (e : Pair N) : ℝ := if e ∈ R i then 1 else 0
  have fp (e) : 0 ≤ f e := by unfold f; split <;> norm_num
  change w i (R i) ≤ (if i ∈ A then t else 1)*(w i (R i)*(1+(∑ e ∈ E, f e)/t))
  rw [mul_left_comm]
  apply le_mul_of_one_le_right (pos _ _)
  split
  · rename_i hi
    obtain ⟨e,he,hs,h⟩ := (payers_mem ..).mp hi
    have u : e ∈ E := by
      apply Finset.mem_sdiff.mpr
      refine ⟨?_,hs⟩
      rcases h with a|⟨k,_,a|⟨lt,a⟩⟩
      · exact mem_union_left _ (mem_union_left _ a)
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,a⟩))
      exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,lt⟩,by
        simpa [capped,cap k] using a⟩)
    have le := single_le_sum (f := f) (fun e _ => fp e) u
    rw [show f e = 1 from ite_eq_left he] at le
    rw [mul_add,mul_div_cancel₀ _ ht.ne']
    linarith
  rw [one_mul]
  exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ => fp _) ht.le)

/-- The all-conflicting weight on a fixed packing. Each prescribed block is
charged once, and the remaining exponent is paid by earlier path hits. -/
theorem conflict_mass (j r : ℕ) (F : Graph N) (B : ι → Graph N)
    (w : ι → Graph N → ℝ) {t M D : ℝ} (ht : 0 < t) (tu : t ≤ 1)
    (hm : 0 ≤ M) (hd : 0 ≤ D)
    (hf : F.card ≤ m) (hc : Fintype.card ι ≤ m) (hb : ∀ i, (B i).card ≤ 4)
    (exc : (exceptional F B).card ≤ 3*r)
    (pos : ∀ i S, 0 ≤ w i S) (mass : ∀ i, ∑ S, w i S ≤ M)
    (cap : ∀ i S, w i S ≠ 0 → S.card ≤ 4*j+1)
    (hit : ∀ i e, e ∉ B i → (∑ S : Graph N with e ∈ S, w i S) ≤ D*t^(4*j+4)) :
    (∑ R : ι → Graph N with ∀ i, ¬Isolated F R i, ∏ i, w i (R i)) ≤
    t^(Fintype.card ι-(4*j+4)*r) * (2*(M + hitBudget m j * D)^Fintype.card ι) := by
  let f (i : ι) := (Fintype.equivFin ι i).val
  let g (i : ι) := Fintype.card ι - f i
  have tot (i k : ι) (ne : i ≠ k) : order f i k ∨ order f k i :=
    lt_or_gt_of_ne (fun eq => ne ((Fintype.equivFin ι).injective (Fin.ext eq)))
  have rev : flip (order f) = order g := by
    funext i k
    have a : f i < Fintype.card ι := (Fintype.equivFin ι i).isLt
    have b : f k < Fintype.card ι := (Fintype.equivFin ι k).isLt
    change (f k < f i) = (Fintype.card ι-f i < Fintype.card ι-f k)
    exact propext (by omega)
  let d := 4*j+4
  let z := Fintype.card ι-d*r
  let H (u : ι → ℕ) (R : ι → Graph N) := ∏ i, tilt (t^d) w j F B u i R
  have nn (u R) : 0 ≤ H u R := prod_nonneg fun i _ => tilt_pos (by positivity) pos _ _ _ _ i _
  have bound (u) : ∑ R, H u R ≤ (M + hitBudget m j*D)^Fintype.card ι :=
    tilted_mass j F B u w (by positivity) hm hd hf hc hb pos mass hit
  apply le_trans (b := ∑ R, t^z*(H f R + H g R))
  · rw [sum_filter]
    apply sum_le_sum
    intro R _
    have nn' := mul_nonneg (pow_nonneg ht.le z) (add_nonneg (nn f R) (nn g R))
    split
    case isFalse => exact nn'
    rename_i bad
    by_cases zero : ∃ i, w i (R i) = 0
    · obtain ⟨i,h⟩ := zero
      rw [prod_eq_zero (mem_univ i) h]
      exact nn'
    push Not at zero
    have c (i) := cap i (R i) (zero i)
    have h := payer_count F R B bad c (order f) tot
    rw [rev] at h
    have rp : 3*r ≤ d*r := Nat.mul_le_mul_right _ (by unfold d; omega)
    have a : z ≤ d*max (payers F R B (order f)).card (payers F R B (order g)).card := by
      unfold z
      unfold d at rp ⊢
      omega
    have side (u) (hu : z ≤ d*(payers F R B (order u)).card) :
        (∏ i, w i (R i)) ≤ t^z*H u R := by
      apply (tilt_bound (pow_pos ht d) pos F R B c u).trans
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le tu hu) (nn u R)
    rw [mul_add]
    rcases le_total (payers F R B (order f)).card (payers F R B (order g)).card with p|p
    · rw [max_eq_right p] at a
      exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (nn f R)) (side g a)
    rw [max_eq_left p] at a
    exact le_add_of_le_of_nonneg (side f a) (mul_nonneg (by positivity) (nn g R))
  rw [← mul_sum,sum_add_distrib,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (bound f) (bound g)) (by positivity)

lemma slice_hit (P : Level N l) (x a b : Fin N) (j : ℕ) (e : Pair N) :
    (∑ S : Graph N with e ∈ S, ((slice P x a b j S).card:ℝ)) =
      (selectedWalks P x a b j (fun γ => e ∈ supp x a γ)).card := by
  let U := selectedWalks P x a b j (fun γ => e ∈ supp x a γ)
  have h := sum_fiberwise U (supp x a) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  apply Eq.trans _ h
  rw [sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases eS : e ∈ S
  · rw [ite_eq_left eS]
    congr 2
    ext γ
    simp only [U,selectedWalks,slice,mem_filter]
    grind
  rw [ite_eq_right eS,filter_eq_empty_iff.mpr (by
    intro γ hγ h'
    exact eS (h' ▸ (Rare.select_mem.mp hγ).2))]
  simp

def price (m j : ℕ) (D : ℝ) := 1+D+hitBudget m j*D

/-- The path charge for a fixed orientation on a typical packing, before the
average over prescribed blocks. The estimate uses actual walk counts. -/
theorem oriented_mass (P : Level N l) (F : Graph N) (x a b : ι → Fin N)
    (ha : ∀ i, x i ≠ a i) (hb : ∀ i, x i ≠ b i)
    (hs : Function.Injective fun i => pair (x i) (a i) (ha i))
    (he : Function.Injective fun i => pair (x i) (b i) (hb i))
    (sf : ∀ i, pair (x i) (a i) (ha i) ∉ F) (ef : ∀ i, pair (x i) (b i) (hb i) ∉ F)
    (hf : F.card ≤ m) (hc : Fintype.card ι ≤ m) (hj : 0 < j)
    {t D : ℝ} (ht : 0 < t) (tu : t ≤ 1) (hd : 0 ≤ D) (hl : 0 < Λ N l j)
    (acc : Accurate P j (D*t^(4*j+4))) :
    (∑ R : ι → Graph N with ∀ i, ¬Isolated F R i,
      ∏ i, ((slice P (x i) (a i) (b i) j (R i)).card:ℝ) / Λ N l j) ≤
    t^(Fintype.card ι-(4*j+4)*(prescribed P (F ∪ univ.image
      (fun i => pair (x i) (b i) (hb i)))).card) * (2*price m j D^Fintype.card ι) := by
  let w (i : ι) (S : Graph N) := ((slice P (x i) (a i) (b i) j S).card:ℝ) / Λ N l j
  by_cases h : ∀ i, (W P (x i) (a i) (b i) j).Nonempty
  case neg =>
    push Not at h
    obtain ⟨i,hi⟩ := h
    have z (S : Graph N) : slice P (x i) (a i) (b i) j S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro γ hg
      have g := (Rare.select_mem.mp hg).1
      simp [hi] at g
    rw [sum_eq_zero (fun R _ => prod_eq_zero (mem_univ i) (by simp [z]))]
    unfold price
    positivity
  have ends (i) : ¬covered P.val (x i) (a i) ∧ covered P.val (x i) (b i) := by
    obtain ⟨γ,hγ⟩ := h i
    exact Valid.endpoint (mem_filter.mp hγ).2 hj
  have third (i) : ∃ z, ({x i,b i,z} : Finset _) ∈ P.val := by
    obtain ⟨T,hT,hx,hy⟩ := (ends i).2
    obtain ⟨z,_,_,rfl⟩ := exists_third (P.property.1.1 _ hT) (hb i) hx hy
    exact ⟨z,hT⟩
  choose z hz using third
  let A (i) := pair (x i) (a i) (ha i)
  let T (i) : Finset (Fin N) := {x i,b i,z i}
  let B (i) := insert (A i) (edges (T i))
  have ex := exceptional_count P F A (fun i => pair (x i) (b i) (hb i)) T hs he sf ef
    (fun i => by simpa [A,pair,insert_subset_iff,covered] using (ends i).1)
    hz (fun i => by simp [T,pair,insert_subset_iff])
  have c (i) : (B i).card ≤ 4 := (card_insert_le ..).trans
    (by rw [edges,pairs_in _ (P.property.1.1 _ (hz i))])
  have ok (i) := acc _ _ _ (ha i) (hb i) (ends i).1 (ends i).2
  apply conflict_mass j _ F B w ht tu (by positivity : 0 ≤ 1+D) hd hf hc c ex
    (fun _ _ => by unfold w; positivity)
  · intro i
    unfold w
    rw [← sum_div,slice_sum,div_le_iff₀ hl,add_mul,one_mul]
    have u := mul_le_of_le_one_right hd (pow_le_one₀ ht.le tu (n := 4*j+4))
    linarith [abs_le.mp (ok i).1,mul_le_mul_of_nonneg_right u hl.le]
  · intro i S u
    have v : (slice P (x i) (a i) (b i) j S).Nonempty := by
      by_contra! e
      simp [w,e] at u
    obtain ⟨γ,hγ⟩ := v
    obtain ⟨v,rfl⟩ := slice_mem.mp hγ
    exact support_size v.1
  intro i e he'
  unfold w
  rw [← sum_div,slice_hit,div_le_iff₀ hl]
  exact (ok i).2 _ (hz i) e (fun eq => he' (mem_insert.mpr (.inl (Subtype.ext eq))))
    (fun h => he' (mem_insert_of_mem (edges_mem.mpr h)))

def blockLimit (m : ℕ) := m + 3*2^(2*m)
def blockFactor (m : ℕ) : ℝ := 2^(2^(2*m)) * 2^m

lemma prescribed_mean {t : ℝ} (ht : 0 < t) (tu : t ≤ 1)
    (s : Rare.TypicalSize N κ (blockLimit m)) (hl : Rare.High N l κ)
    (d n : ℕ) (price : Rare.blockCost (blockLimit m)/N ≤ t^d)
    (U E : Graph N) (hu : U.card ≤ m) (he : E.card ≤ m) :
    uExp (fun P : Level N l => ManyPaths.hat P U * t^(n-d*(prescribed P E).card)) ≤
      blockFactor m * t^n := by
  let V := (Leading.vertices E).powerset
  have hv : V.card ≤ 2^(2*m) := by
    unfold V
    rw [card_powerset]
    exact pow_le_pow_right₀ (by decide) ((Leading.vertex_count E).trans (by omega))
  let g (T : Blocks N) (P : Level N l) :=
    (if T ⊆ P.val ∧ Free P.val U then (1:ℝ) else 0) * (density N l)⁻¹^U.card * t^(n-d*T.card)
  have hp := (s.pos hl).1
  have gn (T P) : 0 ≤ g T P := by unfold g; split <;> positivity
  have h (P : Level N l) : hat P U * t^(n-d*(prescribed P E).card) ≤
      ∑ T ∈ V.powerset, g T P := by
    have sub : prescribed P E ⊆ V := fun _ h => mem_powerset.mpr (mem_filter.mp h).2
    have u : prescribed P E ⊆ P.val := filter_subset ..
    apply le_trans _ (single_le_sum (f := fun T => g T P) (fun _ _ => gn _ _) (mem_powerset.mpr sub))
    simp [g,hat,product_leave,u]
  apply (Prob.Finite.mono h).trans
  rw [Prob.Finite.exp_sum]
  have b (T) (hT : T ∈ V.powerset) :
      uExp (g T) ≤ 2^m*t^n := by
    have a := (card_le_card (mem_powerset.mp hT)).trans hv
    have e : uExp (g T) = Rare.joint l T U * (density N l)⁻¹^U.card * t^(n-d*T.card) := by
      unfold g Rare.joint uProb uExp
      rw [← sum_mul,← sum_mul,mul_div_right_comm,mul_div_right_comm]
      congr!
    rw [e]
    have u := Rare.joint_estimate s hl T U (by unfold blockLimit; omega)
    have hn : 0 ≤ Rare.blockCost (blockLimit m)/N := by unfold Rare.blockCost; positivity
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (u.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn price _) (by positivity)))
      (by positivity : 0 ≤ (density N l)⁻¹^U.card)) (by positivity : 0 ≤ t^(n-d*T.card))).trans
    rw [← pow_mul,mul_pow,inv_pow,show t^(d*T.card) * (2^U.card*density N l^U.card) *
      (density N l^U.card)⁻¹ * t^(n-d*T.card) = 2^U.card*t^(d*T.card+(n-d*T.card)) by
        rw [pow_add]
        field_simp]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hu)
      (pow_le_pow_of_le_one ht.le tu (by omega)) (by positivity) (by positivity)
  apply (sum_le_sum b).trans
  rw [sum_const,nsmul_eq_mul,blockFactor,mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) hv

lemma slice_zero (P : Level N l) (x a b : Fin N) (j : ℕ) (S : Graph N)
    (h : covered P.val x a) : slice P x a b j S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro γ hg
  exact (slice_mem.mp hg).1.2.2.1 h

lemma hat_union {F U : Graph N} (h : Disjoint F U) (P : Level N l) :
    hat P (F ∪ U) = hat P F * hat P U := prod_union h

lemma hat_pos (F : Graph N) (P : Level N l) (hp : 0 < density N l) : 0 ≤ hat P F := by
  rw [hat,product_leave]
  split <;> positivity

def oriented (P : Level N l) (F : Graph N) (x a b : ι → Fin N) (j : ℕ) :=
  ∑ R : ι → Graph N with ∀ i, ¬Isolated F R i,
      ∏ i, ((slice P (x i) (a i) (b i) j (R i)).card:ℝ) / Λ N l j

theorem oriented_average (F : Graph N) (x a b : ι → Fin N)
    (ha : ∀ i, x i ≠ a i) (hb : ∀ i, x i ≠ b i)
    (hs : Function.Injective fun i => pair (x i) (a i) (ha i))
    (he : Function.Injective fun i => pair (x i) (b i) (hb i))
    (sf : ∀ i, pair (x i) (a i) (ha i) ∉ F) (ef : ∀ i, pair (x i) (b i) (hb i) ∉ F)
    (hf : F.card + Fintype.card ι ≤ m) (hj : 0 < j)
    {t D : ℝ} (ht : 0 < t) (tu : t ≤ 1) (hd : 0 ≤ D) (hl : 0 < Λ N l j)
    (s : Rare.TypicalSize N κ (blockLimit m)) (hh : Rare.High N l κ)
    (cost : Rare.blockCost (blockLimit m)/N ≤ t^(4*j+4))
    (good : Level N l → Prop) (acc : ∀ P, good P → Accurate P j (D*t^(4*j+4))) :
    uExp (fun P : Level N l => if good P then
      hat P F * oriented P F x a b j / density N l ^ Fintype.card ι else 0) ≤
      blockFactor m * t^Fintype.card ι * (2*price m j D^Fintype.card ι) := by
  let st (i) := pair (x i) (a i) (ha i)
  let U := F ∪ univ.image st
  let E := F ∪ univ.image (fun i => pair (x i) (b i) (hb i))
  have hU : U.card ≤ m := (card_union_le ..).trans (by
    have a := card_image_le (s := univ) (f := st)
    rw [card_univ] at a
    omega)
  have hE : E.card ≤ m := (card_union_le ..).trans (by
    have a := card_image_le (s := univ) (f := fun i => pair (x i) (b i) (hb i))
    rw [card_univ] at a
    omega)
  let K := 2*price m j D^Fintype.card ι
  let G (P : Level N l) := hat P U * t^(Fintype.card ι-(4*j+4)*(prescribed P E).card)
  have kp : 0 ≤ K := by unfold K price; positivity
  have hp := (s.pos hh).1
  have avg : uExp (fun P => G P * K) ≤ blockFactor m * t^Fintype.card ι * K := by
    rw [uExp,← sum_mul,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (prescribed_mean ht tu s hh _ _ cost U E hU hE) kp
  apply le_trans _ avg
  apply Prob.Finite.mono
  intro P
  have nn : 0 ≤ G P * K := mul_nonneg (mul_nonneg (hat_pos _ _ hp) (by positivity)) kp
  split
  case isFalse => exact nn
  rename_i g
  by_cases h : Free P.val (univ.image st)
  · have dis : Disjoint F (univ.image st) := by
      apply disjoint_right.mpr
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact sf i
    have e : hat P U = hat P F / density N l ^ Fintype.card ι := by
      rw [hat_union dis,show hat P (univ.image st) = _ from product_leave P (univ.image st),
        ite_eq_left h,card_image_of_injective _ hs,card_univ,inv_pow,div_eq_mul_inv]
    unfold G
    rw [e,mul_div_right_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (oriented_mass P F x a b ha hb hs he sf ef
      (by omega : F.card ≤ m) (by omega) hj ht tu hd hl (acc P g))
      (div_nonneg (hat_pos _ _ hp) (by positivity))
  unfold Free at h
  push Not at h
  obtain ⟨e,he',u,hu,sub⟩ := h
  obtain ⟨i,_,rfl⟩ := mem_image.mp he'
  have a' : covered P.val (x i) (a i) :=
    ⟨u,hu,by simpa [st,pair,insert_subset_iff] using sub⟩
  have z : oriented P F x a b j = 0 := sum_eq_zero fun R _ =>
    prod_eq_zero (mem_univ i) (by simp [slice_zero P _ _ _ _ _ a'])
  rw [z,mul_zero,zero_div]
  exact nn

def coarse (N j : ℕ) := (N:ℝ)^(2*j+4)

structure Control (N l j m : ℕ) (κ t D : ℝ) (good : Level N l → Prop) : Prop where
  size : Rare.TypicalSize N κ (blockLimit m)
  high : Rare.High N l κ
  step : 0 < j
  tp : 0 < t
  tu : t ≤ 1
  dp : 0 ≤ D
  lam : (N:ℝ)⁻¹ ≤ Λ N l j
  cost : Rare.blockCost (blockLimit m)/N ≤ t^(4*j+4)
  accurate : ∀ P, good P → Accurate P j (D*t^(4*j+4))
  tail : coarse N j ^ m * uProb (fun P => ¬ good P) ≤ t^m

variable {t D : ℝ} {good : Level N l → Prop}

namespace Control

variable (r : Control N l j m κ t D good)
include r

lemma big : (4:ℝ) ≤ N := by exact_mod_cast r.size.1
lemma np : (0:ℝ) < N := by linarith [r.big]
lemma pp : 0 < density N l := (r.size.pos r.high).1
lemma lp : 0 < Λ N l j := (inv_pos.mpr r.np).trans_le r.lam

lemma limits :
    1 ≤ coarse N j ∧ (density N l)⁻¹ ≤ coarse N j ∧
    2*(1+(N:ℝ)^(2*j)/Λ N l j) / density N l ≤ coarse N j := by
  have n := r.big
  have n' : (1:ℝ) ≤ N := by linarith
  have np := r.np
  have lp := r.lp
  have hp := r.pp
  have pi : (density N l)⁻¹ ≤ N := by rw [inv_le_iff_one_le_mul₀ hp,mul_comm]; exact (r.size.pos r.high).2.2
  have u : (N:ℝ)^(2*j)/Λ N l j ≤ (N:ℝ)^(2*j+1) := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) r.lam).trans
    rw [div_inv_eq_mul,pow_succ]
  unfold coarse
  refine ⟨one_le_pow₀ n',pi.trans (le_self_pow₀ n' (by omega)),?_⟩
  rw [div_eq_mul_inv]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add
    (one_le_pow₀ (n := 2*j+1) n') u) (by norm_num : (0:ℝ) ≤ 2)) pi
    (by positivity) (by positivity)).trans
  rw [show 2*j+4 = (2*j+1)+3 by omega,pow_add _ (2*j+1) 3]
  have z : (4:ℝ)*N ≤ (N:ℝ)^3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by nlinarith) np.le
  linarith [mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (N:ℝ)^(2*j+1))]

lemma hat_coarse (F : Graph N) (P : Level N l) :
    hat P F ≤ coarse N j ^ F.card := by
  rw [hat,product_leave]
  split
  · exact pow_le_pow_left₀ (inv_nonneg.mpr r.pp.le) r.limits.2.1 _
  exact pow_nonneg (zero_le_one.trans r.limits.1) _

lemma raw_coarse (P : Level N l) (x a b : Fin N) :
    ((W P x a b j).card:ℝ)/Λ N l j ≤ (N:ℝ)^(2*j)/Λ N l j := by
  apply div_le_div_of_nonneg_right _ r.lp.le
  simpa [Walk,Fintype.card_fun,pow_mul,sq] using (Nat.cast_le (α := ℝ)).mpr (card_le_univ (W P x a b j))

lemma oriented_coarse (P : Level N l) (F : Graph N) (x a b : ι → Fin N)
    (hf : F.card + Fintype.card ι ≤ m) :
    hat P F * oriented P F x a b j / density N l ^ Fintype.card ι ≤ coarse N j^m := by
  have hp := r.pp
  have lp := r.lp
  have z : 0 < coarse N j := lt_of_lt_of_le zero_lt_one r.limits.1
  let w (i) (S : Graph N) := ((slice P (x i) (a i) (b i) j S).card:ℝ)/Λ N l j
  have h : oriented P F x a b j / density N l ^ Fintype.card ι ≤ coarse N j ^ Fintype.card ι := by
    apply le_trans (b := (∑ R : ι → Graph N, ∏ i, w i (R i))/density N l ^ Fintype.card ι)
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun _ _ _ => prod_nonneg fun _ _ => by positivity)
    rw [← Fintype.prod_sum (κ := fun _ => Graph N) w,← card_univ,← prod_const,← prod_const,
      ← prod_div_distrib]
    refine prod_le_prod₀ (fun i _ => div_nonneg
      (sum_nonneg fun _ _ => by unfold w; positivity) hp.le) ?_
    intro i _
    unfold w
    rw [← sum_div,slice_sum]
    apply le_trans _ r.limits.2.2
    apply div_le_div_of_nonneg_right _ hp.le
    linarith [r.raw_coarse P (x i) (a i) (b i),show 0 ≤ (N:ℝ)^(2*j)/Λ N l j by positivity]
  rw [mul_div_assoc]
  apply le_trans _ (pow_le_pow_right₀ r.limits.1 hf)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left h (hat_pos _ _ hp) |>.trans
    (mul_le_mul_of_nonneg_right (r.hat_coarse F P) (by positivity))

def errCost (m j : ℕ) (D : ℝ) :=
  blockFactor m * (2*price m j D^m) + 1

theorem oriented_full (F : Graph N) (x a b : ι → Fin N)
    (ha : ∀ i, x i ≠ a i) (hb : ∀ i, x i ≠ b i)
    (hs : Function.Injective fun i => pair (x i) (a i) (ha i))
    (he : Function.Injective fun i => pair (x i) (b i) (hb i))
    (sf : ∀ i, pair (x i) (a i) (ha i) ∉ F) (ef : ∀ i, pair (x i) (b i) (hb i) ∉ F)
    (hf : F.card + Fintype.card ι ≤ m) :
    uExp (fun P : Level N l => hat P F * oriented P F x a b j / density N l ^ Fintype.card ι) ≤
      errCost m j D * t^Fintype.card ι := by
  let f (P : Level N l) := hat P F * oriented P F x a b j / density N l ^ Fintype.card ι
  let g (P : Level N l) := if good P then f P else 0
  have e : uExp f ≤ uExp g + coarse N j^m * uProb (fun P => ¬good P) := by
    rw [uProb,← Leading.exp_lin]
    apply Prob.Finite.mono
    intro P
    by_cases h : good P
    · simp [g,h]
    simpa [g,h,f] using r.oriented_coarse P F x a b hf
  have c : 1 ≤ price m j D := by
    have := r.dp
    unfold price
    linarith [show 0 ≤ (hitBudget m j:ℝ)*D by positivity]
  have a : uExp g ≤ _ := oriented_average F x a b ha hb hs he sf ef hf r.step r.tp r.tu
    r.dp r.lp r.size r.high r.cost good r.accurate
  have u : Fintype.card ι ≤ m := by omega
  rw [errCost,add_mul,one_mul]
  apply e.trans
  refine add_le_add (a.trans ?_) (r.tail.trans (pow_le_pow_of_le_one r.tp.le r.tu u))
  rw [mul_right_comm]
  have := r.tp
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c u) (by norm_num))
    (by unfold blockFactor; positivity)
end Control

structure Slot (N : ℕ) where
  root : Fin N
  tip : Bool → Fin N
  ne : ∀ u, root ≠ tip u

def Slot.edge (i : Slot N) (u : Bool) := pair i.root (i.tip u) (i.ne u)
def Slot.delta (i : Slot N) (P : Level N l) :=
  (A P i.root (i.tip false) - A P i.root (i.tip true))/density N l
def Slot.paths (i : Slot N) (j : ℕ) (P : Level N l) :=
  raw P i.root (i.tip false) (i.tip true) j / Λ N l j / density N l
def Slot.env (i : Slot N) (P : Level N l) :=
  (A P i.root (i.tip false) + A P i.root (i.tip true))/density N l

def Separate (F : Graph N) (I : Finset (Slot N)) :=
  ∀ i ∈ I, ∀ u, i.edge u ∉ F ∧ ∀ k ∈ I, k ≠ i → ∀ v, i.edge u ≠ k.edge v

lemma hat_local (F : Graph N) (l : ℕ) : LocalTest F (fun P : Level N l => hat P F) := by
  intro P Q h
  apply prod_congr rfl
  intro e he
  simp only [theta,leave,h.1 _ he]

def both (P : Level N l) (j : ℕ) (i : Slot N) (S : Graph N) (u : Bool) :=
  ((slice P i.root (i.tip u) (i.tip (!u)) j S).card:ℝ) / Λ N l j

lemma signed_abs (P : Level N l) (j : ℕ) (i : Slot N) (S : Graph N) (lp : 0 < Λ N l j) :
    |signed P i.root (i.tip false) (i.tip true) j S / Λ N l j| ≤
      ∑ u, both P j i S u := by
  rw [signed,sub_div,Fintype.sum_bool]
  simp only [both,Bool.not_true,Bool.not_false]
  rw [add_comm]
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]

lemma raw_abs (P : Level N l) (F : Graph N) (j : ℕ) (i : ι → Slot N) (lp : 0 < Λ N l j) :
    |∑ R : ι → Graph N with ∀ a, ¬Isolated F R a,
      ∏ a, signed P (i a).root ((i a).tip false) ((i a).tip true) j (R a) / Λ N l j| ≤
      ∑ u : ι → Bool, oriented P F (fun a => (i a).root)
        (fun a => (i a).tip (u a)) (fun a => (i a).tip (!u a)) j := by
  unfold oriented
  rw [sum_comm (s := univ)]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro R _
  rw [abs_prod]
  apply le_trans (b := ∏ a, ∑ u, both P j (i a) (R a) u)
  · exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun a _ => signed_abs _ _ _ _ lp)
  rw [Fintype.prod_sum (κ := fun _ => Bool)]
  exact le_rfl

lemma normalized_cancel (F : Graph N) (j : ℕ) (i : ι → Slot N) (hj : 0 < j) (l : ℕ) :
    uExp (fun P : Level N l => hat P F * ∏ a, (i a).paths j P) =
    uExp (fun P : Level N l => hat P F *
      (∑ R : ι → Graph N with ∀ a, ¬Isolated F R a,
        ∏ a, signed P (i a).root ((i a).tip false) ((i a).tip true) j (R a) / Λ N l j) /
      density N l ^ Fintype.card ι) := by
  have h := toggle_cancellation hj (fun a => (i a).root) (fun a => (i a).tip false)
    (fun a => (i a).tip true) (hat_local F l)
  rw [sum_comm (s := univ.filter _)] at h
  simp_rw [← mul_sum] at h
  simp only [uExp,Slot.paths,prod_div_distrib,prod_const,card_univ,← sum_div,
    ← mul_div_assoc]
  rw [h]

theorem Control.signed_average (r : Control N l j m κ t D good)
    (F : Graph N) (I : Finset (Slot N)) (sep : Separate F I) (hf : F.card+I.card ≤ m) :
    |uExp (fun P : Level N l => hat P F * ∏ i ∈ I, i.paths j P)| ≤
      2^m * Control.errCost m j D * t^I.card := by
  let Z (P : Level N l) (u : I → Bool) := hat P F *
    oriented P F (fun a : I => a.val.root) (fun a => a.val.tip (u a))
      (fun a => a.val.tip (!u a)) j / density N l ^ Fintype.card I
  have card : Fintype.card I = I.card := Fintype.card_coe _
  have e (u : I → Bool) : uExp (fun P => Z P u) ≤ Control.errCost m j D * t^I.card := by
    have inj (v : I → Bool) : Function.Injective fun a : I => a.val.edge (v a) := by
      intro a b h
      by_contra ne
      exact (sep _ a.property (v a)).2 _ b.property (fun e => ne (Subtype.ext e.symm)) (v b) h
    rw [← card]
    exact r.oriented_full F _ _ _ (fun a : I => a.val.ne (u a)) (fun a => a.val.ne (!u a))
      (inj u) (inj fun a => !u a) (fun a => (sep _ a.property _).1)
      (fun a => (sep _ a.property _).1) (by omega)
  have a (P : Level N l) : (∏ i ∈ I, i.paths j P) = ∏ i : I, i.val.paths j P :=
    (prod_attach I (fun i => i.paths j P)).symm
  simp_rw [a]
  rw [normalized_cancel F j (fun i : I => i.val) r.step]
  apply le_trans (b := uExp (fun P => ∑ u, Z P u))
  · simp only [uExp,abs_div,Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro P _
    have h := hat_pos F P r.pp
    have hp := r.pp
    simp only [Z,← sum_div,← mul_sum,abs_div,abs_mul,abs_of_nonneg h,
      abs_of_pos (pow_pos hp (Fintype.card I))]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ h
    convert raw_abs P F j (fun i : I => i.val) r.lp using 1
    congr!
  rw [Prob.Finite.exp_sum]
  apply (sum_le_sum (fun u _ => e u)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_bool,card,
    Nat.cast_pow,Nat.cast_ofNat,mul_assoc (2^m:ℝ)]
  have := r.dp
  have := r.tp
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
    (by unfold Control.errCost price blockFactor; positivity)

variable {I J : Finset (Slot N)} {F : Graph N} {i : Slot N}

lemma Separate.sub (h : Separate F I) (s : J ⊆ I) : Separate F J :=
  fun _ hi u => ⟨(h _ (s hi) u).1,fun k hk => (h _ (s hi) u).2 k (s hk)⟩

lemma Separate.take (h : Separate F (insert i I)) (hi : i ∉ I) (u : Bool) :
    Separate (insert (i.edge u) F) I := by
  intro k hk v
  have a := h _ (mem_insert_of_mem hk) v
  have b := a.2 i (mem_insert_self ..) (fun e => hi (e ▸ hk)) u
  exact ⟨by simp [b,a.1],fun z hz => a.2 _ (mem_insert_of_mem hz)⟩

lemma take_hat (P : Level N l) (h : Separate F (insert i I)) (u : Bool) :
    hat P (insert (i.edge u) F) = A P i.root (i.tip u) / density N l * hat P F := by
  rw [hat,prod_insert (h _ (mem_insert_self ..) u).1,theta,add_sub_cancel]
  simp [A,i.ne,Slot.edge,hat]

lemma env_mean (r : Control N l j m κ t D good)
    (h : Separate F I) (hf : F.card+I.card ≤ m) :
    uExp (fun P : Level N l => hat P F * ∏ i ∈ I, i.env P) ≤ 2^I.card*2^m := by
  induction I using Finset.induction_on generalizing F with
  | empty =>
    have := r.size.nonempty r.high
    simp only [card_empty,add_zero] at hf
    simp only [prod_empty,mul_one,hat_mean,card_empty,pow_zero,one_mul,rho]
    have hp := r.pp
    have b := (r.size.prob_bounds r.high F (by unfold blockLimit; omega)).1
    rw [mul_pow,← div_le_iff₀ (by positivity)] at b
    exact b.trans (pow_le_pow_right₀ (by norm_num) hf)
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hf ⊢
    have b (u) := ih (h.take hi u) (by have := card_insert_le (i.edge u) F; omega)
    have e (P : Level N l) : hat P F * ∏ k ∈ insert i I, k.env P =
        hat P (insert (i.edge false) F)*(∏ k ∈ I, k.env P) +
        1*(hat P (insert (i.edge true) F)*(∏ k ∈ I, k.env P)) := by
      rw [prod_insert hi,take_hat P h,take_hat P h,Slot.env]
      ring
    simp_rw [e]
    rw [Leading.exp_lin,pow_succ]
    linarith [b false,b true]

def Slot.err (i : Slot N) (j : ℕ) (P : Level N l) := i.delta P-i.paths j P

def mixedMean (l j : ℕ) (F : Graph N) (I J : Finset (Slot N)) :=
  uExp fun P : Level N l => hat P F * (∏ i ∈ I, i.paths j P) * ∏ i ∈ J, i.err j P

lemma signed_mix (r : Control N l j m κ t D good)
    (h : Separate F (I ∪ J)) (d : Disjoint I J) (hf : F.card+I.card+J.card ≤ m) :
    |mixedMean l j F I J| ≤ 3^J.card*(2^m * Control.errCost m j D) * t^I.card := by
  have p := r.tp
  have u := r.dp
  have K : 0 ≤ Control.errCost m j D := by unfold Control.errCost price blockFactor; positivity
  induction J using Finset.induction_on generalizing F I with
  | empty =>
    rw [union_empty] at h
    simpa [mixedMean] using r.signed_average F I h (by simp at hf; omega)
  | @insert i J hi ih =>
    rw [card_insert_of_notMem hi] at hf ⊢
    rw [union_insert] at h
    obtain ⟨ni,d'⟩ := disjoint_insert_right.mp d
    have n : i ∉ I ∪ J := by simp [ni,hi]
    have b (v) := ih (h.take n v) d' (by have := card_insert_le (i.edge v) F; omega)
    have a := ih (F := F) (I := insert i I) (by rw [insert_union]; exact h)
      (disjoint_insert_left.mpr ⟨hi,d'⟩) (by rw [card_insert_of_notMem ni]; omega)
    have eq : mixedMean l j F I (insert i J) =
        mixedMean l j (insert (i.edge false) F) I J - mixedMean l j (insert (i.edge true) F) I J -
        mixedMean l j F (insert i I) J := by
      unfold mixedMean uExp
      rw [← sub_div,← sub_div,← sum_sub_distrib,← sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro P _
      simp only [prod_insert hi,prod_insert ni,take_hat P h,Slot.err,Slot.delta]
      ring
    rw [card_insert_of_notMem ni,pow_succ t,mul_left_comm _ (t^I.card)] at a
    rw [eq,pow_succ]
    apply (abs_sub ..).trans
    apply (add_le_add ((abs_sub ..).trans (add_le_add (b false) (b true))) a).trans
    linarith [mul_le_of_le_one_right
      (show 0 ≤ 3^J.card*(2^m*Control.errCost m j D)*t^I.card by positivity) r.tu]

lemma bounds (r : Control N l j m κ t D good) (P : Level N l) (i : Slot N) :
    |i.paths j P| ≤ coarse N j ∧ |i.err j P| ≤ coarse N j ∧ 0 ≤ i.env P ∧
    (good P → |i.paths j P| ≤ (1+D)*i.env P ∧ |i.err j P| ≤ t*(1+D)*i.env P) := by
  have hp := r.pp
  have lp := r.lp
  have dp := r.dp
  have tp := r.tp
  have u : |i.delta P| ≤ i.env P := by
    rw [Slot.delta,Slot.env,abs_div,abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    exact (abs_sub ..).trans (by rw [abs_of_nonneg (apos ..),abs_of_nonneg (apos ..)])
  have y : i.env P ≤ 2/density N l := by
    apply div_le_div_of_nonneg_right _ hp.le
    rcases binary P i.root (i.tip false) with h|h <;>
      rcases binary P i.root (i.tip true) with k|k <;> linarith
  have z : |i.paths j P| ≤ 2*((N:ℝ)^(2*j)/Λ N l j) / density N l := by
    rw [Slot.paths,raw,sub_div,abs_div,abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    apply (abs_sub ..).trans
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),two_mul]
    exact add_le_add (r.raw_coarse ..) (r.raw_coarse ..)
  have e : 2/density N l + 2*((N:ℝ)^(2*j)/Λ N l j)/density N l ≤ coarse N j := by
    rw [← add_div,← show 2*(1+(N:ℝ)^(2*j)/Λ N l j) = 2+2*((N:ℝ)^(2*j)/Λ N l j) by ring]
    exact r.limits.2.2
  have ep := (abs_nonneg _).trans u
  refine ⟨by linarith, (abs_sub ..).trans ((add_le_add (u.trans y) z).trans e),ep,?_⟩
  intro hg
  have w : |i.err j P| ≤ D*t^(4*j+4)*i.env P := by
    rw [Slot.err,Slot.paths,Slot.delta,Slot.env,← sub_div,abs_div,abs_of_pos hp,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp.le
    exact replacement (r.accurate P hg) (i.ne _) (i.ne _) r.step lp (by positivity)
  have h : |i.err j P| ≤ D*t*i.env P := w.trans (by
    apply mul_le_mul_of_nonneg_right _ ep
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one tp.le r.tu (by omega)) dp)
  constructor
  · unfold Slot.err at h
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp h,abs_le.mp u,
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right dp r.tu) ep]
  exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) ep)

lemma error_mix (r : Control N l j m κ t D good)
    (h : Separate F (I ∪ J)) (d : Disjoint I J) (hf : F.card+I.card+J.card ≤ m) :
    |mixedMean l j F I J| ≤ ((1+D)^m*(2^m*2^m)+1) * t^J.card := by
  let f (P : Level N l) := hat P F * (∏ i ∈ I, i.paths j P) * ∏ i ∈ J, i.err j P
  let g (P : Level N l) := hat P F * ∏ i ∈ I ∪ J, i.env P
  have tp := r.tp
  have dp := r.dp
  have z := zero_le_one.trans r.limits.1
  have c : (I ∪ J).card ≤ m := by rw [card_union_of_disjoint d]; omega
  have le (P : Level N l) :
      |f P| ≤ ((1+D)^m*t^J.card)*g P + coarse N j^m*(if ¬good P then 1 else 0) := by
    have p := hat_pos F P r.pp
    have e (i : Slot N) := (bounds r P i).2.2.1
    have gp : 0 ≤ g P := mul_nonneg p (prod_nonneg fun i _ => e i)
    unfold f
    rw [abs_mul,abs_mul,abs_of_nonneg p,abs_prod,abs_prod]
    by_cases hg : good P
    · rw [ite_eq_right (not_not.mpr hg),mul_zero,add_zero]
      apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (show 1 ≤ 1+D by linarith) c) (pow_nonneg tp.le J.card)) gp)
      apply (mul_le_mul (mul_le_mul_of_nonneg_left
        (prod_le_prod₀ (s := I) (fun _ _ => abs_nonneg _) (fun i _ =>
          ((bounds r P i).2.2.2 hg).1)) p)
        (prod_le_prod₀ (s := J) (fun _ _ => abs_nonneg _) (fun i _ =>
          ((bounds r P i).2.2.2 hg).2)) (by positivity)
        (mul_nonneg p (prod_nonneg fun i _ => mul_nonneg (by positivity) (e i)))).trans
      unfold g
      rw [card_union_of_disjoint d,pow_add,prod_union d,prod_mul_distrib,prod_mul_distrib,
        prod_const,prod_const,mul_pow]
      exact le_of_eq (by ring)
    rw [ite_eq_left hg,mul_one]
    apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) gp)
    apply le_trans _ (pow_le_pow_right₀ r.limits.1 hf)
    rw [pow_add,pow_add]
    have paths := prod_le_prod₀ (s := I) (fun _ _ => abs_nonneg _)
      (fun i _ => (bounds r P i).1)
    have errs := prod_le_prod₀ (s := J) (fun _ _ => abs_nonneg _)
      (fun i _ => (bounds r P i).2.1)
    rw [prod_const] at paths errs
    exact mul_le_mul (mul_le_mul (r.hat_coarse _ _) paths (by positivity) (by positivity))
      errs (by positivity) (by positivity)
  have aux : |uExp f| ≤ uExp (fun P => |f P|) := by
    rw [uExp,uExp,abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)
  have a := env_mean r h (by rw [card_union_of_disjoint d]; omega)
  apply (aux.trans (Prob.Finite.mono le)).trans
  rw [linear,add_mul,one_mul]
  refine add_le_add ?_ ?_
  swap
  · have tail := r.tail.trans (pow_le_pow_of_le_one tp.le r.tu (show J.card ≤ m by omega))
    unfold uProb at tail
    convert tail using 1
    congr!
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact a.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) c) (by positivity))

def manyCost (m j : ℕ) (D : ℝ) :=
  2^m*(3^m*(2^m*Control.errCost m j D) + ((1+D)^m*(2^m*2^m)+1))

theorem many_finite (r : Control N l j m κ t D good)
    (h : Separate F I) (hf : F.card+I.card ≤ m) :
    |uExp (fun P : Level N l => hat P F * ∏ i ∈ I, i.delta P)| ≤
      manyCost m j D * Real.sqrt t ^ I.card := by
  have p := r.tp
  have dp := r.dp
  have kp : 0 ≤ Control.errCost m j D := by unfold Control.errCost blockFactor price; positivity
  have e (P : Level N l) : hat P F * (∏ i ∈ I, i.delta P) =
      ∑ J ∈ I.powerset, hat P F * (∏ i ∈ J, i.paths j P) * ∏ i ∈ I \ J, i.err j P := by
    have g (i : Slot N) : i.delta P = i.paths j P + i.err j P := by rw [Slot.err,add_sub_cancel]
    simp_rw [g]
    rw [prod_add,mul_sum]
    simp only [mul_assoc]
  simp_rw [e]
  rw [Prob.Finite.exp_sum,manyCost,mul_assoc]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ _ ∈ I.powerset,
    (3^m*(2^m*Control.errCost m j D)+((1+D)^m*(2^m*2^m)+1))*Real.sqrt t ^ I.card)
  · apply sum_le_sum
    intro J hj
    have js := mem_powerset.mp hj
    have u : J ∪ (I \ J) = I := union_sdiff_of_subset js
    have s : Separate F (J ∪ (I \ J)) := by rw [u]; exact h
    have d : Disjoint J (I \ J) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
    have c := card_union_of_disjoint d
    rw [u] at c
    have b (n : ℕ) (h : I.card ≤ 2*n) : t^n ≤ Real.sqrt t ^ I.card := by
      have g : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr r.tu
      simpa only [pow_mul,Real.sq_sqrt p.le] using pow_le_pow_of_le_one
        (Real.sqrt_nonneg t) g h
    by_cases jbig : I.card ≤ 2*J.card
    · apply (signed_mix r s d (by omega)).trans
      apply mul_le_mul _ (b _ jbig) (by positivity) (by positivity)
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)) (by positivity)
    apply (error_mix r s d (by omega)).trans
    exact mul_le_mul (le_add_of_nonneg_left (by positivity)) (b _ (by omega))
      (by positivity) (by positivity)
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

open Real

def charge (N j : ℕ) (κ : ℝ) := ε N κ ^ ((4*j+4:ℝ)⁻¹)

lemma charge_pow (N j : ℕ) (κ : ℝ) : charge N j κ ^ (4*j+4) = ε N κ := by
  have p : 0 ≤ ε N κ := by unfold ε; positivity
  rw [charge,← Real.rpow_mul_natCast p]
  push_cast
  rw [inv_mul_cancel₀ (by positivity),Real.rpow_one]

lemma charge_sqrt (N j k : ℕ) (κ : ℝ) :
    Real.sqrt (charge N j κ)^k = ε N κ ^ ((k:ℝ)/(8*(j+1:ℝ))) := by
  have p : 0 ≤ ε N κ := by unfold ε; positivity
  rw [charge,Real.sqrt_eq_rpow,← Real.rpow_mul p,← Real.rpow_mul_natCast p]
  congr 1
  field_simp
  ring

theorem control_eventually (hk : 0 < κ) (ku : κ < 1) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ l, Dense N l κ → ∃ c : ℝ,
      Control N l (steps κ) m κ (charge N (steps κ) κ) (pathConstant (steps κ)) (Event c) := by
  let j := steps κ
  let k := (2*j+4)*m+m+1
  let A := Rare.blockCost (blockLimit m)
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by unfold k; omega)
  obtain ⟨c,N₀,hc,h⟩ := typical (κ/2) k (by linarith) kp
  have v := ((tendsto_rpow_atTop (by linarith : 0 < κ/2)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  have w := ((tendsto_rpow_atTop (by linarith : 0 < 1+(-κ/4))).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop A)
  have b := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4+2*exp 1*exp 1))
  filter_upwards [Rare.eventual_size hk ku (blockLimit m),eventually_regime hk ku hc,
    eventually_ge_atTop N₀,v,w,b] with N s g hn a cost big
  intro l hl
  have r := g l hl
  have := s.nonempty (l := l) hl.1
  have np : (0:ℝ) < N := by linarith [r.hn]
  have lo : (1:ℝ) ≤ N := r.hn.le
  have hp : (N:ℝ)^(κ/2) ≤ Typical.h N l := by
    change 2 ≤ (N:ℝ)^(κ/2) at a
    have e : (N:ℝ)^κ = (N:ℝ)^(κ/2)*(N:ℝ)^(κ/2) := by rw [← rpow_add np]; congr 1; ring
    nlinarith [hl.1]
  have hj : 0 < j := Nat.mul_pos (by decide) r.ll
  have tu : charge N j κ ≤ 1 := Real.rpow_le_one r.ep.le r.eu (by positivity)
  have tp : 0 < charge N j κ := Real.rpow_pos_of_pos r.ep _
  have dp : 0 ≤ pathConstant j := by unfold pathConstant; have := loss_pos (j-1); positivity
  refine ⟨c,s,hl.1,hj,tp,tu,dp,(Rare.Regime_bounds r).2.2.2.2.1 j,?_,?_,?_⟩
  · rw [charge_pow,div_le_iff₀ np,mul_comm]
    change A ≤ (N:ℝ)^(1+ -κ/4) at cost
    rwa [Real.rpow_add np,Real.rpow_one] at cost
  · intro P ev
    rw [charge_pow]
    have e : steps κ = (steps κ-1)+1 := by change 0 < steps κ at hj; omega
    rw [e]
    exact accurate r ev (by change j ≤ j-1+1; omega)
  have ti : (N:ℝ)⁻¹ ≤ charge N j κ := by
    apply le_trans _ (pow_le_of_le_one tp.le tu (show 4*j+4 ≠ 0 by omega))
    rw [charge_pow,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le lo (by linarith)
  apply (mul_le_mul_of_nonneg_left (h N hn l hp) (by unfold coarse; positivity :
    0 ≤ coarse N (steps κ)^m)).trans
  apply le_trans _ (pow_le_pow_left₀ (by positivity) ti m)
  change 4+2*exp 1*exp 1 ≤ (N:ℝ) at big
  rw [Real.rpow_neg np.le,Real.rpow_natCast,inv_pow,coarse,← pow_mul]
  unfold k j
  rw [pow_succ,pow_add]
  field_simp
  linarith

/-- Proposition 3.12. Endpoint pairs may share vertices. Only the tested
pairs themselves must be distinct across slots and disjoint from F. -/
theorem many_paths (hk : 0 < κ) (ku : κ < 1) (m : ℕ) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l, Dense N l κ →
      ∀ (F : Graph N) (I : Finset (Slot N)), Separate F I → F.card + I.card ≤ m →
        |uExp (fun P : Level N l => hat P F * ∏ i ∈ I, i.delta P)| ≤
          C * ε N κ ^ ((I.card:ℝ)/(8*(steps κ+1:ℝ))) := by
  obtain ⟨N₀,h⟩ := eventually_atTop.mp (control_eventually hk ku m)
  refine ⟨manyCost m (steps κ) (pathConstant (steps κ)),N₀,fun N hn l hl F I s f => ?_⟩
  obtain ⟨_,r⟩ := h N hn l hl
  rw [← charge_sqrt]
  exact many_finite r s f

end StsV4.Partial.ManyPaths
end
end
