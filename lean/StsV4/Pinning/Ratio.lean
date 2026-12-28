module

public import StsV4.Pinning.LocalLaw
public import StsV4.Pinning.ParityMultinomial
public import StsV4.Partial.Rare

/-!
# Ratios of neighbouring degree classes

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Section 4.7 of *The Asymptotic Number of Steiner Triple Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760).

* `Step d d' u v`: `d' = d + 2·1_u - 2·1_v`.
* `replace_mem`, `card_mv_eq`: replacing the block `uxy` by `vxy` is a bijection of marked packings.
* `mainTerm_mv`, `psi_mv_sub`: the main terms of the two prescriptions.
* `U`, `Ups`: the functions `𝖴` and `Υ` of (4.21).
* `lemma_4_8`: **Lemma 4.8**. The class `Ω(d')` is nonempty because the forward prescription has positive
  probability; only then are probabilities in `Ω(d')` used.
* `telescope`: all classes in the window are nonempty, and (4.20) is added along a path of lists.
* `normalized`: **equation (4.22)**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Pinning.Ratio

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Pinning.LocalLaw
open StsV4.Pinning.Concentration (freeDeg_bot Hyp hyp_of_window large card_of_mem_host mem_host_iff cls mem_cls)

variable {N : ℕ}

/-! ### Replacing one block -/

/-- The list `d' = d + 2·1_u - 2·1_v`. -/
structure Step (d d' : Fin N → ℕ) (u v : Fin N) : Prop where
  ne : u ≠ v
  up : d' u = d u + 2
  down : d v = d' v + 2
  other : ∀ w, w ≠ u → w ≠ v → d' w = d w

lemma Step.symm {d d' : Fin N → ℕ} {u v : Fin N} (h : Step d d' u v) : Step d' d v u :=
  ⟨h.ne.symm, h.down, h.up, fun w h1 h2 => (h.other w h2 h1).symm⟩

/-- Four different points. -/
structure Dist (u v x y : Fin N) : Prop where
  uv : u ≠ v
  ux : u ≠ x
  uy : u ≠ y
  vx : v ≠ x
  vy : v ≠ y
  xy : x ≠ y

lemma Dist.swap {u v x y : Fin N} (h : Dist u v x y) : Dist v u x y :=
  ⟨h.uv.symm, h.vx, h.vy, h.ux, h.uy, h.xy⟩

/-- The prescription of the block `uxy` and the free pairs `vx`, `vy`. -/
def mv (u v x y : Fin N) : Prescription (Fin N) := block {u, x, y} ∪ pair s(v, x) ∪ pair s(v, y)

/-- The block `uxy` is replaced by `vxy`. -/
def replace (u v x y : Fin N) (P : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) :=
  insert {v, x, y} (P.erase {u, x, y})

section Replace

variable {d d' : Fin N → ℕ} {u v x y : Fin N} {P : Finset (Finset (Fin N))}

lemma holds_mv : Holds ⊥ P (mv u v x y) ↔ ({u, x, y} : Finset (Fin N)) ∈ P ∧
    (freeLeave ⊥ P).Adj v x ∧ (freeLeave ⊥ P).Adj v y := by
  rw [mv, holds_union, holds_union, holds_block, holds_pair, holds_pair, and_assoc]

lemma free_adj {a b : Fin N} : (freeLeave ⊥ P).Adj a b ↔ a ≠ b ∧ ∀ c ∈ P, ¬(a ∈ c ∧ b ∈ c) := by
  change ((leaveGraph P).Adj a b ∧ ¬(⊥ : SimpleGraph (Fin N)).Adj a b) ↔ _
  rw [leaveGraph_adj]; simp

theorem replace_mem (hD : Dist u v x y) (hs : Step d d' u v) (hP : P ∈ host ⊥ d)
    (hH : Holds ⊥ P (mv u v x y)) : replace u v x y P ∈ host ⊥ d' ∧
      Holds ⊥ (replace u v x y P) (mv v u x y) ∧ replace v u x y (replace u v x y P) = P := by
  obtain ⟨hb, h1, h2⟩ := holds_mv.1 hH
  obtain ⟨hp, -, hd⟩ := mem_host.1 hP
  rw [free_adj] at h1 h2
  set b : Finset (Fin N) := {u, x, y} with hbd
  set b' : Finset (Fin N) := {v, x, y} with hbd'
  have hb' : b' ∉ P := fun h => h1.2 _ h ⟨by simp [hbd'], by simp [hbd']⟩
  have hvb : v ∉ b := by simp [hbd, hD.uv.symm, hD.vx, hD.vy]
  have hub' : u ∉ b' := by simp [hbd', hD.uv, hD.ux, hD.uy]
  have hbb : b' ≠ b := fun h => hvb (h ▸ by simp [hbd'])
  set P₀ := P.erase b with hP₀
  have hPi : insert b P₀ = P := insert_erase hb
  have hbP₀ : b ∉ P₀ := notMem_erase _ _
  have hb'P₀ : b' ∉ P₀ := fun h => hb' (mem_of_mem_erase h)
  have hback : replace v u x y (replace u v x y P) = P := by
    unfold replace
    rw [← hbd, ← hbd', erase_insert hb'P₀, hPi]
  -- two points of `b'` are in no other block
  have key : ∀ c ∈ P₀, ∀ i j, i ≠ j → i ∈ c → j ∈ c → i ∈ b' → j ∈ b' → False := by
    intro c hc i j hij hi hj hi' hj'
    obtain ⟨hcb, hcP⟩ := mem_erase.1 hc
    have hxy : ¬(x ∈ c ∧ y ∈ c) := fun h => hcb
      (hp.2 x y hD.xy c hcP b hb h.1 h.2 (by simp [hbd]) (by simp [hbd]))
    have hvx := h1.2 c hcP
    have hvy := h2.2 c hcP
    simp only [hbd', mem_insert, mem_singleton] at hi' hj'
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;> tauto
  have hQ : IsPacking (replace u v x y P) := by
    refine ⟨fun c hc => ?_, fun i j hij c hc c' hc' hi hj hi' hj' => ?_⟩
    · rcases mem_insert.1 hc with rfl | hc
      · exact card_triple hD.vx hD.vy hD.xy
      · exact hp.1 c (mem_of_mem_erase hc)
    · rcases mem_insert.1 hc with rfl | hc <;> rcases mem_insert.1 hc' with rfl | hc'
      · rfl
      · exact (key c' hc' i j hij hi' hj' hi hj).elim
      · exact (key c hc i j hij hi hj hi' hj').elim
      · exact hp.2 i j hij c (mem_of_mem_erase hc) c' (mem_of_mem_erase hc') hi hj hi' hj'
  -- the free pairs at `u`
  have hfree : ∀ z, z = x ∨ z = y → (freeLeave ⊥ (replace u v x y P)).Adj u z := by
    intro z hz
    have huz : u ≠ z := by rcases hz with rfl | rfl; exacts [hD.ux, hD.uy]
    have hzb : z ∈ b := by rcases hz with rfl | rfl <;> simp [hbd]
    refine free_adj.2 ⟨huz, fun c hc h => ?_⟩
    rcases mem_insert.1 hc with rfl | hc
    · exact hub' h.1
    · obtain ⟨hcb, hcP⟩ := mem_erase.1 hc
      exact hcb (hp.2 u z huz c hcP b hb h.1 h.2 (by simp [hbd]) hzb)
  refine ⟨mem_host.2 ⟨hQ, bot_le, fun w => ?_⟩, holds_mv.2 ⟨mem_insert_self _ _,
    hfree x (Or.inl rfl), hfree y (Or.inr rfl)⟩, hback⟩
  -- the degrees
  have e1 := leaveDeg_add hp w
  have e2 := leaveDeg_add hQ w
  have e3 := hd w
  rw [freeDeg_bot] at e3 ⊢
  have e4 : (P.filter fun c => w ∈ c).card = (P₀.filter fun c => w ∈ c).card + if w ∈ b then 1 else 0 := by
    rw [← hPi, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem fun h' => hbP₀ (mem_filter.1 h').1]
    · rfl
  have e5 : ((replace u v x y P).filter fun c => w ∈ c).card =
      (P₀.filter fun c => w ∈ c).card + if w ∈ b' then 1 else 0 := by
    rw [replace, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem fun h' => hb'P₀ (mem_filter.1 h').1]
    · rfl
  rw [e4, e3] at e1
  rw [e5] at e2
  by_cases hwu : w = u
  · subst hwu
    rw [ite_eq_left (by simp [hbd])] at e1
    rw [ite_eq_right hub'] at e2
    have := hs.up
    omega
  by_cases hwv : w = v
  · subst hwv
    rw [ite_eq_right hvb] at e1
    rw [ite_eq_left (by simp [hbd'])] at e2
    have := hs.down
    omega
  have h3 : w ∈ b ↔ w ∈ b' := by simp [hbd, hbd', hwu, hwv]
  have := hs.other w hwu hwv
  by_cases h4 : w ∈ b
  · rw [ite_eq_left h4] at e1
    rw [ite_eq_left (h3.1 h4)] at e2
    omega
  · rw [ite_eq_right h4] at e1
    rw [ite_eq_right fun h => h4 (h3.2 h)] at e2
    omega

open Classical in
/-- **The bijection of marked packings.** -/
theorem card_mv_eq (hD : Dist u v x y) (hs : Step d d' u v) :
    ((host ⊥ d).filter fun P => Holds ⊥ P (mv u v x y)).card =
      ((host ⊥ d').filter fun P => Holds ⊥ P (mv v u x y)).card := by
  refine card_bij' (fun P _ => replace u v x y P) (fun P _ => replace v u x y P) ?_ ?_ ?_ ?_
  · intro P hP
    obtain ⟨h1, h2⟩ := mem_filter.1 hP
    obtain ⟨h3, h4, -⟩ := replace_mem hD hs h1 h2
    exact mem_filter.2 ⟨h3, h4⟩
  · intro P hP
    obtain ⟨h1, h2⟩ := mem_filter.1 hP
    obtain ⟨h3, h4, -⟩ := replace_mem hD.swap hs.symm h1 h2
    exact mem_filter.2 ⟨h3, h4⟩
  · intro P hP
    obtain ⟨h1, h2⟩ := mem_filter.1 hP
    exact (replace_mem hD hs h1 h2).2.2
  · intro P hP
    obtain ⟨h1, h2⟩ := mem_filter.1 hP
    exact (replace_mem hD.swap hs.symm h1 h2).2.2

/-- The exact identity between the two probabilities. -/
theorem card_mul_prob (hD : Dist u v x y) (hs : Step d d' u v) (h0 : (host (⊥ : SimpleGraph (Fin N)) d).Nonempty)
    (h1 : (host (⊥ : SimpleGraph (Fin N)) d').Nonempty) :
    ((host ⊥ d).card : ℝ) * prob ⊥ (host ⊥ d) (mv u v x y) =
      (host ⊥ d').card * prob ⊥ (host ⊥ d') (mv v u x y) := by
  have h2 : ((host (⊥ : SimpleGraph (Fin N)) d).card : ℝ) ≠ 0 := by exact_mod_cast h0.card_pos.ne'
  have h3 : ((host (⊥ : SimpleGraph (Fin N)) d').card : ℝ) ≠ 0 := by exact_mod_cast h1.card_pos.ne'
  rw [prob, prob, mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h3, sum_ind_eq_card, sum_ind_eq_card]
  exact_mod_cast card_mv_eq hD hs

/-- A positive forward probability gives a packing in the neighbouring class. -/
theorem nonempty_of_pos (hD : Dist u v x y) (hs : Step d d' u v)
    (h : 0 < prob ⊥ (host ⊥ d) (mv u v x y)) : (host (⊥ : SimpleGraph (Fin N)) d').Nonempty := by
  by_contra h1
  rw [not_nonempty_iff_eq_empty] at h1
  have h2 := card_mv_eq hD hs
  rw [h1, filter_empty, card_empty] at h2
  rw [prob, sum_ind_eq_card, h2, Nat.cast_zero, zero_div] at h
  exact lt_irrefl _ h

end Replace

/-! ### The main terms -/

section Main

variable {d d' : Fin N → ℕ} {u v x y : Fin N}

lemma pairs_block (hD : Dist u v x y) :
    (block {u, x, y}).pairs = {s(u, x), s(u, y), s(x, y)} := by
  rw [← pairsOf_triple hD.ux hD.uy hD.xy]
  ext z; simp [Local.Prescription.mem_pairs, blockPairs]

lemma pairs_mv (hD : Dist u v x y) :
    (mv u v x y).pairs = {s(u, x), s(u, y), s(v, x), s(v, y), s(x, y)} := by
  rw [mv, pairs_union_pair, pairs_union_pair, pairs_block hD]
  ext z
  simp only [mem_insert, mem_singleton]
  tauto

lemma compat₀ (hD : Dist u v x y) : Compatible ⊥ (block {u, x, y}) := by
  have h := compatible_union_block (compatible_empty (⊥ : SimpleGraph (Fin N))) hD.ux hD.uy hD.xy
    (by simp [pairs_empty]) (by simp [pairs_empty]) (by simp [pairs_empty])
  convert h using 1
  ext z <;> simp

lemma vx_notMem (hD : Dist u v x y) : s(v, x) ∉ (block {u, x, y}).pairs := by
  rw [pairs_block hD]
  simp [hD.uv.symm, hD.vx, hD.vy, hD.xy]

lemma vy_notMem (hD : Dist u v x y) : s(v, y) ∉ (block {u, x, y} ∪ pair s(v, x)).pairs := by
  rw [pairs_union_pair, pairs_block hD]
  simp [hD.uv.symm, hD.vx, hD.vy, hD.xy.symm]

lemma compat₁ (hD : Dist u v x y) : Compatible ⊥ (block {u, x, y} ∪ pair s(v, x)) :=
  compatible_union_pair (compat₀ hD) hD.vx (vx_notMem hD)

lemma compat_mv (hD : Dist u v x y) : Compatible ⊥ (mv u v x y) :=
  compatible_union_pair (compat₁ hD) hD.vy (vy_notMem hD)

lemma blocks_mv : (mv u v x y).blocks.card = 1 := by simp [mv]

lemma free_eq_mv : (mv u v x y).free = {s(v, x), s(v, y)} := by
  simp only [mv, free_union, free_block, free_pair, empty_union]; rfl

lemma free_mv (hD : Dist u v x y) : (mv u v x y).free.card = 2 := by
  rw [free_eq_mv, card_pair]
  exact fun h => hD.xy (Sym2.congr_right.1 h)

lemma size_mv (hD : Dist u v x y) : (mv u v x y).size = 3 := by
  rw [Prescription.size, blocks_mv, free_mv hD]

lemma fdeg_mv (hD : Dist u v x y) (w : Fin N) :
    (mv u v x y).fdeg w = if w = v then 2 else if w = x ∨ w = y then 1 else 0 := by
  have hne : s(v, x) ≠ s(v, y) := fun h => hD.xy (Sym2.congr_right.1 h)
  rw [fdeg, free_eq_mv, filter_insert, filter_singleton]
  by_cases h1 : w = v
  · subst h1; simp [card_pair hne]
  · by_cases h2 : w = x
    · subst h2; simp [h1, hD.xy]
    · by_cases h3 : w = y
      · subst h3; simp [h1, h2]
      · simp [h1, h2, h3]

theorem mainTerm_mv (hD : Dist u v x y) (d : Fin N → ℕ) : mainTerm ⊥ d (mv u v x y) =
    (N : ℝ)⁻¹ * ((d v : ℝ) * (d v - 1) * d x * d y) / degSum d ^ 2 := by
  have e0 : mainTerm ⊥ d (block {u, x, y}) = (N : ℝ)⁻¹ := by
    have h : (∅ : Prescription (Fin N)) ∪ block {u, x, y} = block {u, x, y} := by ext z <;> simp
    have h1 := mainTerm_union_block (d := d) (S := ∅) (b := {u, x, y}) (h.symm ▸ compat₀ hD) (by simp)
    rw [h, mainTerm_empty, Fintype.card_fin] at h1
    rw [h1, one_div]
  have f0 : ∀ w, (block ({u, x, y} : Finset (Fin N))).fdeg w = 0 := fun w => by simp [fdeg]
  have f1 : (block {u, x, y} ∪ pair s(v, x)).fdeg v = 1 := by simp [fdeg, filter_singleton]
  have f2 : (block {u, x, y} ∪ pair s(v, x)).fdeg y = 0 := by
    simp [fdeg, filter_singleton, hD.vy.symm, hD.xy.symm]
  have h1 := mainTerm_union_free (d := d) (compat₁ hD) (by simp)
  have h2 := mainTerm_union_free (d := d) (compat_mv hD) (fun h => vy_notMem hD
    (Local.Prescription.mem_pairs.2 (Or.inl h)))
  rw [mv, h2, h1, e0, f0, f0, f1, f2]
  push_cast
  ring

/-- `𝖴(d) = 𝖵/(4N) + 𝖵²/(4N²h²)`. -/
noncomputable def U (d : Fin N → ℕ) : ℝ :=
  degVar d / (4 * N) + degVar d ^ 2 / (4 * N ^ 2 * meanDeg d ^ 2)

/-- `Υ(d) = e^{-𝖴(d)} ∏ 1/d_i!`. -/
noncomputable def Ups (d : Fin N → ℕ) : ℝ := Real.exp (-U d) * ∏ i, ((d i).factorial : ℝ)⁻¹

lemma Ups_pos (d : Fin N → ℕ) : 0 < Ups d :=
  mul_pos (Real.exp_pos _) (prod_pos fun i _ => by positivity)

lemma log_Ups (d : Fin N → ℕ) : Real.log (Ups d) = -U d - ∑ i, Real.log ((d i).factorial) := by
  rw [Ups, Real.log_mul (Real.exp_pos _).ne' (prod_pos fun i _ => by positivity).ne', Real.log_exp,
    Real.log_prod fun i _ => by positivity]
  simp only [Real.log_inv, sum_neg_distrib]
  ring

/-- Sums over all points for two neighbouring lists. -/
lemma Step.sum_sub (hs : Step d d' u v) (f : ℕ → ℝ) :
    ∑ i, f (d' i) - ∑ i, f (d i) = f (d u + 2) - f (d u) + (f (d' v) - f (d' v + 2)) := by
  rw [← sum_sub_distrib, Fintype.sum_eq_add u v hs.ne, hs.up, hs.down]
  intro w hw
  rw [hs.other w hw.1 hw.2, sub_self]

lemma Step.degSum (hs : Step d d' u v) : degSum d' = degSum d := by
  have h := hs.sum_sub fun n => (n : ℝ)
  push_cast at h
  unfold Local.degSum
  linarith

lemma Step.meanDeg (hs : Step d d' u v) : meanDeg d' = meanDeg d := by
  unfold Local.meanDeg; rw [hs.degSum]

/-- `ϑ = d_u - d_v + 2`. -/
noncomputable def th (d : Fin N → ℕ) (u v : Fin N) : ℝ := (d u : ℝ) - d v + 2

lemma Step.degVar (hs : Step d d' u v) : degVar d' = degVar d + 4 * th d u v := by
  have h := hs.sum_sub fun n => ((n : ℝ) - Local.meanDeg d) ^ 2
  have h1 : (d v : ℝ) = d' v + 2 := by exact_mod_cast hs.down
  push_cast at h
  unfold Local.degVar
  rw [hs.meanDeg, th, h1]
  linear_combination h

/-- The residual degrees of the two prescriptions agree. -/
lemma resid_mv (hD : Dist u v x y) (hs : Step d d' u v) :
    resid d' (mv v u x y) = resid d (mv u v x y) := by
  funext w
  rw [resid, resid, hs.meanDeg, fdeg_mv hD, fdeg_mv hD.swap]
  by_cases h1 : w = u
  · subst h1
    have h2 : (d' w : ℝ) = d w + 2 := by exact_mod_cast hs.up
    simp [hD.uv, hD.ux, hD.uy, h2]
  by_cases h3 : w = v
  · subst h3
    have h2 : (d w : ℝ) = d' w + 2 := by exact_mod_cast hs.down
    simp [hD.uv.symm, hD.vx, hD.vy, h2]
  rw [hs.other w h1 h3]
  simp [h1, h3]

/-- The sum of squares of the residual degrees. -/
lemma sum_resid_mv (hD : Dist u v x y) (d : Fin N → ℕ) :
    ∑ w, resid d (mv u v x y) w ^ 2 - degVar d = 4 - 4 * (d v - meanDeg d) +
      (1 - 2 * (d x - meanDeg d)) + (1 - 2 * (d y - meanDeg d)) := by
  have h1 : ∀ w, resid d (mv u v x y) w ^ 2 - ((d w : ℝ) - meanDeg d) ^ 2 =
      (if w = v then 4 - 4 * (d w - meanDeg d) else 0) +
        (if w = x then 1 - 2 * (d w - meanDeg d) else 0) +
          if w = y then 1 - 2 * (d w - meanDeg d) else 0 := by
    intro w
    rw [resid, fdeg_mv hD]
    by_cases h1 : w = v
    · subst h1; simp [hD.vx, hD.vy]; ring
    by_cases h2 : w = x
    · subst h2; simp [h1, hD.xy]; ring
    by_cases h3 : w = y
    · subst h3; simp [h1, h2]; ring
    simp [h1, h2, h3]
  rw [degVar, ← sum_sub_distrib, sum_congr rfl fun w _ => h1 w, sum_add_distrib, sum_add_distrib]
  simp

/-- **The difference of the two values of `Ψ`.** Only the terms with `𝖵`, `β` and `γ` remain. -/
theorem psi_mv_sub (hD : Dist u v x y) (hs : Step d d' u v) :
    psi d (mv u v x y) - psi d' (mv v u x y) =
      gammaOf d * (∑ w, resid d (mv u v x y) w ^ 2 - degVar d) -
        gammaOf d' * (∑ w, resid d (mv u v x y) w ^ 2 - degVar d') -
          2 * (betaOf d ^ 2 - betaOf d' ^ 2) / meanDeg d := by
  have hp : (mv v u x y).pairs = (mv u v x y).pairs := by
    rw [pairs_mv hD, pairs_mv hD.swap]
    ext z; simp only [mem_insert, mem_singleton]; tauto
  have hg : ∀ w, (mv v u x y).gdeg w = (mv u v x y).gdeg w := fun w => by simp only [gdeg, hp]
  have ht : triangles (mv v u x y) = triangles (mv u v x y) := by simp only [triangles, hp]
  rw [psi, psi, resid_mv hD hs, hs.meanDeg, blocks_mv, blocks_mv, free_mv hD, free_mv hD.swap, hp, ht]
  simp only [hg]
  push_cast
  ring

end Main

/-- The algebra behind Lemma 4.8. -/
lemma algebra {n h ρ b V θ X : ℝ} (hn : 1 ≤ n) (hh : 1 ≤ h) (hb : 1 ≤ b) (hρ0 : 0 ≤ ρ) (hρb : ρ ^ 2 = b * h)
    (hρh : ρ ≤ h) (hV0 : 0 ≤ V) (hV : V ≤ n * ρ ^ 2) (hθ : |θ| ≤ 4 * ρ) (hX : |X| ≤ 14 * ρ) :
    |((-1 / 4 - V / (n * h) / (2 * h)) * X - (-1 / 4 - (V + 4 * θ) / (n * h) / (2 * h)) * (X - 4 * θ) -
      2 * ((V / (n * h)) ^ 2 - ((V + 4 * θ) / (n * h)) ^ 2) / h) / n +
      (((V + 4 * θ) / (4 * n) + (V + 4 * θ) ^ 2 / (4 * n ^ 2 * h ^ 2)) -
        (V / (4 * n) + V ^ 2 / (4 * n ^ 2 * h ^ 2)))| ≤ 752 * b * (h / n) ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hh0 : 0 < h := by linarith
  set β := V / (n * h) with hβ
  have hVβ : V = β * (n * h) := by rw [hβ]; field_simp
  have hβ0 : 0 ≤ β := by positivity
  have hβb : β ≤ b := by
    rw [hβ, div_le_iff₀ (by positivity)]
    calc V ≤ n * ρ ^ 2 := hV
      _ = b * (n * h) := by rw [hρb]; ring
  have e : (((-1 / 4 - V / (n * h) / (2 * h)) * X - (-1 / 4 - (V + 4 * θ) / (n * h) / (2 * h)) *
      (X - 4 * θ) - 2 * ((V / (n * h)) ^ 2 - ((V + 4 * θ) / (n * h)) ^ 2) / h) / n +
      (((V + 4 * θ) / (4 * n) + (V + 4 * θ) ^ 2 / (4 * n ^ 2 * h ^ 2)) -
        (V / (4 * n) + V ^ 2 / (4 * n ^ 2 * h ^ 2)))) =
      (2 * θ * X - 4 * θ ^ 2 + 8 * θ * (2 * β + 4 * θ / (n * h))) / (n ^ 2 * h ^ 2) := by
    rw [hVβ]
    field_simp
    ring
  rw [← hβ] at e
  rw [e, abs_div, abs_of_pos (by positivity : 0 < n ^ 2 * h ^ 2), div_le_iff₀ (by positivity)]
  have a1 : |2 * θ * X| ≤ 112 * ρ ^ 2 := by
    rw [abs_mul, abs_mul, abs_two]
    calc 2 * |θ| * |X| ≤ 2 * (4 * ρ) * (14 * ρ) := by gcongr
      _ = _ := by ring
  have a2 : |4 * θ ^ 2| ≤ 64 * ρ ^ 2 := by
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc 4 * |θ| ^ 2 ≤ 4 * (4 * ρ) ^ 2 := by gcongr
      _ = _ := by ring
  have a3 : |4 * θ / (n * h)| ≤ 16 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by positivity : 0 < n * h),
      div_le_iff₀ (by positivity)]
    calc 4 * |θ| ≤ 4 * (4 * h) := by linarith
      _ = 16 * (1 * h) := by ring
      _ ≤ 16 * (n * h) := by gcongr
  have a4 : |8 * θ * (2 * β + 4 * θ / (n * h))| ≤ 576 * b * h := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have : |2 * β + 4 * θ / (n * h)| ≤ 18 * b := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * β)]
      linarith
    calc 8 * |θ| * |2 * β + 4 * θ / (n * h)| ≤ 8 * (4 * h) * (18 * b) := by gcongr; linarith
      _ = _ := by ring
  have a5 : |2 * θ * X - 4 * θ ^ 2 + 8 * θ * (2 * β + 4 * θ / (n * h))| ≤ 752 * b * h := by
    refine (abs_add_le _ _).trans ?_
    have := (abs_sub (2 * θ * X) (4 * θ ^ 2))
    rw [hρb] at a1 a2
    linarith
  refine a5.trans ?_
  have e2 : 752 * b * (h / n) ^ 2 * (n ^ 2 * h ^ 2) = 752 * b * h * h ^ 3 := by field_simp
  rw [e2]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh)

lemma log_approx {z : ℝ} (hz : |z| ≤ 1 / 2) : |Real.log (1 + z) - z| ≤ 2 * z ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have h3 : 0 < 1 + z := by linarith
  have h4 := Real.log_le_sub_one_of_pos h3
  have h5 := Real.one_sub_inv_le_log_of_pos h3
  have h6 : z - 2 * z ^ 2 ≤ 1 - (1 + z)⁻¹ := by
    have h7 : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp; ring
    rw [h7, le_div_iff₀ h3]
    nlinarith [sq_nonneg z]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg z]

/-! ### Lemma 4.8 -/

section Lemma48

variable {κ A₁ A₂ c : ℝ}

lemma exists_out (s : Finset (Fin N)) (h : s.card < N) : ∃ x, x ∉ s := by
  by_contra h'
  push Not at h'
  rw [eq_univ_of_forall h', card_univ, Fintype.card_fin] at h
  exact lt_irrefl _ h

lemma exists_dist (hN : 4 ≤ N) {u v : Fin N} (huv : u ≠ v) : ∃ x y, Dist u v x y := by
  obtain ⟨x, hx⟩ := exists_out {u, v} ((card_le_two).trans_lt (by omega))
  obtain ⟨y, hy⟩ := exists_out {u, v, x} ((card_le_three).trans_lt (by omega))
  simp only [mem_insert, mem_singleton, not_or] at hx hy
  exact ⟨x, y, huv, Ne.symm hx.1, Ne.symm hy.1, Ne.symm hx.2, Ne.symm hy.2.1, Ne.symm hy.2.2⟩

/-- The logarithm of a probability from the local law. -/
lemma log_prob {d : Fin N → ℕ} {S : Prescription (Fin N)} {C K₂ : ℝ} (hS : S.size ≤ 3)
    (hc : Compatible ⊥ S) (hh : 1 ≤ meanDeg d) (hN : (1 : ℝ) ≤ N) (hhN : meanDeg d ≤ N)
    (hlo : ∀ v, meanDeg d / 2 + (3 : ℕ) ≤ d v) (hhi : ∀ v, (d v : ℝ) ≤ 2 * meanDeg d) (hC : 0 ≤ C)
    (hK : K₂ = cPsi 2 3 + 64 * C) (hK₂ : 2 * K₂ * meanDeg d ≤ N)
    (hlaw : |prob ⊥ (host ⊥ d) S - hatMainTerm d S| ≤
      C * (weight (meanDeg d) S * (meanDeg d / N) ^ 2)) :
    0 < mainTerm ⊥ d S ∧ 0 < prob ⊥ (host ⊥ d) S ∧
      |Real.log (prob ⊥ (host ⊥ d) S) - Real.log (mainTerm ⊥ d S) - psi d S / N| ≤
        (64 * C + 2 * K₂ ^ 2) * (meanDeg d / N) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hw0 : 0 < weight (meanDeg d) S := by
    have h1 := Host.weight_ge (V := Fin N) (h := meanDeg d) (S := S) (by rwa [Fintype.card_fin]) hh 3 hS
    rw [Fintype.card_fin] at h1
    exact lt_of_lt_of_le (by positivity) h1
  have hge := Host.mainTerm_ge (F := ⊥) hc hS hh hlo
  norm_num at hge
  have hψ := abs_psi_le (K := 2) hh (by norm_num) hhi hS hc
  set h := meanDeg d with hhd
  set M := mainTerm ⊥ d S with hM
  set P := prob ⊥ (host ⊥ d) S with hP
  have hM0 : 0 < M := by linarith
  set a := psi d S / N with ha
  have hhat : hatMainTerm d S = M * (1 + a) := by rw [hatMainTerm, Fintype.card_fin]
  rw [hhat] at hlaw
  set q := h / N with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hN0]; exact hhN
  have hqq : q ^ 2 ≤ q := by nlinarith
  have hcP := cPsi_nonneg (K := 2) (B := 3) (by norm_num)
  have hK0 : 0 ≤ K₂ := by rw [hK]; positivity
  have ha1 : |a| ≤ cPsi 2 3 * q := by
    rw [ha, abs_div, abs_of_pos hN0, hq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hψ hN0.le
  set δ := P / M - (1 + a) with hδ
  have hδ1 : |δ| ≤ 64 * C * q ^ 2 := by
    have h1 : δ = (P - M * (1 + a)) / M := by rw [hδ]; field_simp
    rw [h1, abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
    refine hlaw.trans ?_
    calc C * (weight h S * q ^ 2) ≤ C * ((64 * M) * q ^ 2) := by gcongr
      _ = _ := by ring
  have hz : |a + δ| ≤ K₂ * q := by
    refine (abs_add_le _ _).trans ?_
    have : 64 * C * q ^ 2 ≤ 64 * C * q := by gcongr
    rw [hK]; linarith
  have hz2 : |a + δ| ≤ 1 / 2 := by
    refine hz.trans ?_
    rw [hq, ← mul_div_assoc, div_le_iff₀ hN0]; linarith
  have hPM : P = M * (1 + (a + δ)) := by rw [hδ]; field_simp; ring
  have hpos : 0 < 1 + (a + δ) := by linarith [(abs_le.1 hz2).1]
  refine ⟨hM0, by rw [hPM]; positivity, ?_⟩
  rw [hPM, Real.log_mul hM0.ne' hpos.ne']
  have h1 := log_approx hz2
  have h2 : (a + δ) ^ 2 ≤ K₂ ^ 2 * q ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have h3 : Real.log M + Real.log (1 + (a + δ)) - Real.log M - a =
      (Real.log (1 + (a + δ)) - (a + δ)) + δ := by ring
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- For large `N` the window is thin, and `h` is small compared with `N`. -/
lemma thin (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hc : 1 ≤ c) (K : ℝ)
    (hK : 0 ≤ K) : ∃ N₀ : ℕ, ∀ N ≥ N₀, 4 ≤ N ∧ ∀ d : Fin N → ℕ, Win κ A₁ A₂ c d →
      Hyp d (meanDeg d) c ∧ 2 * K * meanDeg d ≤ N ∧ (∀ v, meanDeg d / 2 + (3 : ℕ) ≤ d v) := by
  obtain ⟨N₁, hN₁⟩ := hyp_of_window h0 h1 hA₁ hA₂ hc
  obtain ⟨N₂, hN₂⟩ := large h0 h1 hA₁ hA₂ (16 * c ^ 2 + 2 * K + 12) 1
  refine ⟨max N₁ (max N₂ 4), fun N hN => ⟨((le_max_right _ _).trans (le_max_right _ _)).trans hN,
    fun d hW => ?_⟩⟩
  have H := hN₁ N ((le_max_left _ _).trans hN) d _ hW.lo hW.hi hW.win
  obtain ⟨-, k2, k3⟩ := hN₂ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN) _ hW.lo hW.hi
  rw [pow_one] at k2 k3
  have hL := H.log1
  have hh := H.h1
  set h := meanDeg d
  set L := Real.log N
  have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  refine ⟨H, ?_, fun v => ?_⟩
  · have e1 : 2 * K * h ≤ (16 * c ^ 2 + 2 * K + 12) * h ^ 3 * L := by
      calc 2 * K * h = 2 * K * h ^ 1 * 1 := by ring
        _ ≤ (16 * c ^ 2 + 2 * K + 12) * h ^ 3 * L := by
            have g1 : h ^ 1 ≤ h ^ 3 := pow_le_pow_right₀ hh (by norm_num)
            have g2 : 2 * K ≤ 16 * c ^ 2 + 2 * K + 12 := by linarith
            gcongr
    linarith
  · have e1 : c * √(h * L) ≤ h / 4 := by
      refine le_of_sq_le_sq ?_ (by linarith)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : 16 * c ^ 2 * L ≤ h := by nlinarith
      nlinarith
    have e2 : 12 ≤ h := by nlinarith
    have e3 := (abs_le.1 (hW.win v)).1
    push_cast
    linarith

/-- **Lemma 4.8.** Let `d` and `d' = d + 2·1_u - 2·1_v` both be in the window (4.1), and let `Ω(d) ≠ ∅`.
Then `Ω(d') ≠ ∅` and `log (|Ω(d')| / |Ω(d)|) = log Υ(d') - log Υ(d) + O(h² log N / N²)`. -/
theorem lemma_4_8 (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N ≥ N₀, ∀ (d d' : Fin N → ℕ) (u v : Fin N), Win κ A₁ A₂ c d →
      Win κ A₁ A₂ c d' → Step d d' u v → (host (⊥ : SimpleGraph (Fin N)) d).Nonempty →
      (host (⊥ : SimpleGraph (Fin N)) d').Nonempty ∧
      |Real.log ((host (⊥ : SimpleGraph (Fin N)) d').card / (host (⊥ : SimpleGraph (Fin N)) d).card) -
        (Real.log (Ups d') - Real.log (Ups d))| ≤ C * (Real.log N * (meanDeg d / N) ^ 2) := by
  obtain ⟨C, N₁, hC1, hlaw⟩ := law h0 h1 hA₁ hA₂ hc 3
  set K₂ := cPsi 2 3 + 64 * C with hK₂
  have hcP := cPsi_nonneg (K := 2) (B := 3) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := thin h0 h1 hA₁ hA₂ hc K₂ (by rw [hK₂]; positivity)
  refine ⟨752 * c ^ 2 + 2 * (64 * C + 2 * K₂ ^ 2), max N₁ N₂, by positivity, ?_⟩
  intro N hN d d' u v hW hW' hs hne
  obtain ⟨hN4, hN₂'⟩ := hN₂ N ((le_max_right _ _).trans hN)
  have hN₁' := (le_max_left _ _).trans hN
  obtain ⟨H, hK, hlo⟩ := hN₂' d hW
  obtain ⟨H', hK', hlo'⟩ := hN₂' d' hW'
  obtain ⟨x, y, hD⟩ := exists_dist hN4 hs.ne
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hhN : ∀ {d : Fin N → ℕ}, Hyp d (meanDeg d) c → meanDeg d ≤ N := fun H => by
    have := H.cube; have := H.h1; nlinarith
  obtain ⟨m1, p1, e1⟩ := log_prob (S := mv u v x y) (size_mv hD).le (compat_mv hD) H.h1 hN1 (hhN H) hlo
    H.deg_le (by linarith) hK₂ hK ((hlaw N hN₁' d hW hne).2 _ (size_mv hD).le)
  -- the neighbouring class is nonempty
  have hne' := nonempty_of_pos hD hs p1
  refine ⟨hne', ?_⟩
  obtain ⟨m2, p2, e2⟩ := log_prob (S := mv v u x y) (size_mv hD.swap).le (compat_mv hD.swap) H'.h1 hN1
    (hhN H') hlo' H'.deg_le (by linarith) hK₂ hK' ((hlaw N hN₁' d' hW' hne').2 _ (size_mv hD.swap).le)
  have hmul := card_mul_prob hD hs hne hne'
  have hΩ : (0 : ℝ) < (host (⊥ : SimpleGraph (Fin N)) d).card := by exact_mod_cast hne.card_pos
  have hΩ' : (0 : ℝ) < (host (⊥ : SimpleGraph (Fin N)) d').card := by exact_mod_cast hne'.card_pos
  have hmean := hs.meanDeg
  rw [hmean] at e2
  set h := meanDeg d with hh
  set P₁ := prob ⊥ (host ⊥ d) (mv u v x y)
  set P₂ := prob ⊥ (host ⊥ d') (mv v u x y)
  have k1 : Real.log ((host (⊥ : SimpleGraph (Fin N)) d').card / (host (⊥ : SimpleGraph (Fin N)) d).card) =
      Real.log P₁ - Real.log P₂ := by
    have h2 := congrArg Real.log hmul
    rw [Real.log_mul hΩ.ne' p1.ne', Real.log_mul hΩ'.ne' p2.ne'] at h2
    rw [Real.log_div hΩ'.ne' hΩ.ne']
    linarith
  -- the leading terms
  have hDpos : 0 < degSum d := by
    have h2 := degSum_eq H.h1
    rw [Fintype.card_fin] at h2
    have := H.h1
    rw [h2]; positivity
  have hdpos : ∀ w, (4 : ℝ) ≤ d w := fun w => by
    have h2 := hlo w; have h3 := H.h1; push_cast at h2
    have h4 : (3 : ℝ) < d w := by linarith
    have h5 : 3 < d w := by exact_mod_cast h4
    exact_mod_cast h5
  have hdv : (d v : ℝ) = d' v + 2 := by exact_mod_cast hs.down
  have hdu : (d' u : ℝ) = d u + 2 := by exact_mod_cast hs.up
  have hd'v : (0 : ℝ) ≤ d' v := Nat.cast_nonneg _
  have k2 : Real.log (mainTerm ⊥ d (mv u v x y)) - Real.log (mainTerm ⊥ d' (mv v u x y)) =
      -(∑ i, Real.log ((d' i).factorial) - ∑ i, Real.log ((d i).factorial)) := by
    have f1 : ∀ n : ℕ, Real.log ((n + 2).factorial) =
        Real.log (((n : ℝ) + 2) * (n + 1)) + Real.log (n.factorial) := by
      intro n
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have f2 := hs.sum_sub fun n => Real.log (n.factorial)
    simp only [f1] at f2
    rw [f2, mainTerm_mv hD, mainTerm_mv hD.swap, hs.degSum, hs.other x hD.ux.symm hD.vx.symm,
      hs.other y hD.uy.symm hD.vy.symm, hdu, hdv, ← Real.log_div]
    · have g1 : (0 : ℝ) < d x := by linarith [hdpos x]
      have g2 : (0 : ℝ) < d y := by linarith [hdpos y]
      have g3 : (0 : ℝ) < d u := by linarith [hdpos u]
      have e : (N : ℝ)⁻¹ * (((d' v : ℝ) + 2) * (d' v + 2 - 1) * d x * d y) / degSum d ^ 2 /
          ((N : ℝ)⁻¹ * (((d u : ℝ) + 2) * (d u + 2 - 1) * d x * d y) / degSum d ^ 2) =
          (((d' v : ℝ) + 2) * (d' v + 1)) / (((d u : ℝ) + 2) * (d u + 1)) := by
        have g4 : (d u : ℝ) + 2 - 1 = d u + 1 := by ring
        have g5 : (d' v : ℝ) + 2 - 1 = d' v + 1 := by ring
        rw [g4, g5]
        field_simp
      rw [e, Real.log_div (by positivity) (by positivity)]
      ring
    · rw [mainTerm_mv hD, hdv] at m1; exact m1.ne'
    · rw [mainTerm_mv hD.swap, hs.degSum, hs.other x hD.ux.symm hD.vx.symm,
        hs.other y hD.uy.symm hD.vy.symm, hdu] at m2
      exact m2.ne'
  -- the second-order terms
  have hL := H.log1
  have hh1 := H.h1
  have hu1 := H.u1
  set ρ := c * √(h * Real.log N) with hρ
  have hρ2 : ρ ^ 2 = c ^ 2 * Real.log N * h := by
    rw [hρ, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hwin : ∀ i, |(d i : ℝ) - h| ≤ ρ := H.win
  have k3 := algebra (n := N) (h := h) (ρ := ρ) (b := c ^ 2 * Real.log N) (V := degVar d)
    (θ := th d u v) (X := ∑ w, resid d (mv u v x y) w ^ 2 - degVar d) hN1 hh1
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) hL) (by linarith) hρ2 H.uh
    (sum_nonneg fun _ _ => sq_nonneg _) (by
      have : ∀ i ∈ (univ : Finset (Fin N)), ((d i : ℝ) - h) ^ 2 ≤ ρ ^ 2 := fun i _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hwin i) 2
      have h2 := sum_le_card_nsmul _ _ _ this
      rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at h2)
    (by
      have a1 := abs_le.1 (hwin u)
      have a2 := abs_le.1 (hwin v)
      rw [th, abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
    (by
      rw [sum_resid_mv hD]
      have a1 := abs_le.1 (hwin x)
      have a2 := abs_le.1 (hwin v)
      have a3 := abs_le.1 (hwin y)
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2])
  have hDe : degSum d = N * h := by have h2 := degSum_eq H.h1; rwa [Fintype.card_fin] at h2
  have k4 : psi d (mv u v x y) / N - psi d' (mv v u x y) / N + (U d' - U d) =
      ((-1 / 4 - degVar d / (N * h) / (2 * h)) * (∑ w, resid d (mv u v x y) w ^ 2 - degVar d) -
        (-1 / 4 - (degVar d + 4 * th d u v) / (N * h) / (2 * h)) *
          ((∑ w, resid d (mv u v x y) w ^ 2 - degVar d) - 4 * th d u v) -
        2 * ((degVar d / (N * h)) ^ 2 - ((degVar d + 4 * th d u v) / (N * h)) ^ 2) / h) / N +
      (((degVar d + 4 * th d u v) / (4 * N) + (degVar d + 4 * th d u v) ^ 2 / (4 * N ^ 2 * h ^ 2)) -
        (degVar d / (4 * N) + degVar d ^ 2 / (4 * N ^ 2 * h ^ 2))) := by
    rw [← sub_div, psi_mv_sub hD hs, U, U, hs.degVar, hs.meanDeg, gammaOf, gammaOf, betaOf, betaOf,
      hs.degVar, hs.degSum, hs.meanDeg, hDe, ← hh]
    ring
  rw [← k4] at k3
  rw [k1, log_Ups, log_Ups]
  have e3 : Real.log P₁ - Real.log P₂ - (-U d' - ∑ i, Real.log ((d' i).factorial) -
      (-U d - ∑ i, Real.log ((d i).factorial))) =
      (Real.log P₁ - Real.log (mainTerm ⊥ d (mv u v x y)) - psi d (mv u v x y) / N) -
        (Real.log P₂ - Real.log (mainTerm ⊥ d' (mv v u x y)) - psi d' (mv v u x y) / N) +
        (psi d (mv u v x y) / N - psi d' (mv v u x y) / N + (U d' - U d)) := by
    linarith
  rw [e3]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add e1 e2)) k3).trans ?_)
  have hq : 0 ≤ (h / N) ^ 2 := sq_nonneg _
  have e4 : (64 * C + 2 * K₂ ^ 2) * (h / N) ^ 2 ≤ (64 * C + 2 * K₂ ^ 2) * (Real.log N * (h / N) ^ 2) := by
    refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hq hL) (by positivity)
  linarith

/-! ### Telescoping -/

/-- The `ℓ¹` distance of two lists. -/
def l1 (d d' : Fin N → ℕ) : ℕ := ∑ i, ((d i : ℤ) - d' i).natAbs

/-- `log |Ω(d)| - log Υ(d)`. -/
noncomputable def F (d : Fin N → ℕ) : ℝ :=
  Real.log (host (⊥ : SimpleGraph (Fin N)) d).card - Real.log (Ups d)

/-- **Adding (4.20) along a path of lists.** Two units are moved from a coordinate in excess to one in
deficit, and parity prevents overshooting. -/
theorem telescope {h ρ e : ℝ} (he : 0 ≤ e)
    (hstep : ∀ (d d' : Fin N → ℕ) (u v : Fin N), meanDeg d = h → (∀ i, |(d i : ℝ) - h| ≤ ρ) →
      (∀ i, |(d' i : ℝ) - h| ≤ ρ) → Step d d' u v → (host (⊥ : SimpleGraph (Fin N)) d).Nonempty →
      (host (⊥ : SimpleGraph (Fin N)) d').Nonempty ∧ |F d' - F d| ≤ e) :
    ∀ (n : ℕ) (d d' : Fin N → ℕ), l1 d d' = n → meanDeg d = h → degSum d = degSum d' →
      (∀ i, |(d i : ℝ) - h| ≤ ρ) → (∀ i, |(d' i : ℝ) - h| ≤ ρ) → (∀ i, d i % 2 = d' i % 2) →
      (host (⊥ : SimpleGraph (Fin N)) d).Nonempty →
      (host (⊥ : SimpleGraph (Fin N)) d').Nonempty ∧ |F d' - F d| ≤ n * e := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d d' hn hmean hsum hw hw' hpar hne
  by_cases hdd : d = d'
  · subst hdd
    refine ⟨hne, ?_⟩
    rw [sub_self, abs_zero]; positivity
  have hsumN : ∑ i, d i = ∑ i, d' i := by unfold degSum at hsum; exact_mod_cast hsum
  have hu : ∃ u, d u < d' u := by
    by_contra h1
    push Not at h1
    refine hdd (funext fun i => ?_)
    exact ((sum_eq_sum_iff_of_le fun i _ => h1 i).1 hsumN.symm i (mem_univ i)).symm
  have hv : ∃ v, d' v < d v := by
    by_contra h1
    push Not at h1
    refine hdd (funext fun i => ?_)
    exact (sum_eq_sum_iff_of_le fun i _ => h1 i).1 hsumN i (mem_univ i)
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  have huv : u ≠ v := fun h1 => by subst h1; omega
  have pu := hpar u
  have pv := hpar v
  set d₁ : Fin N → ℕ := fun w => if w = u then d u + 2 else if w = v then d v - 2 else d w with hd₁
  have h1u : d₁ u = d u + 2 := by simp [hd₁]
  have h1v : d₁ v = d v - 2 := by simp [hd₁, huv.symm]
  have h1o : ∀ w, w ≠ u → w ≠ v → d₁ w = d w := fun w h1 h2 => by simp [hd₁, h1, h2]
  have hs : Step d d₁ u v := ⟨huv, h1u, by rw [h1v]; omega, h1o⟩
  have hw₁ : ∀ i, |(d₁ i : ℝ) - h| ≤ ρ := by
    intro i
    by_cases hiu : i = u
    · subst hiu
      have a1 : (d i : ℝ) ≤ d₁ i := by exact_mod_cast (by omega : d i ≤ d₁ i)
      have a2 : (d₁ i : ℝ) ≤ d' i := by exact_mod_cast (by omega : d₁ i ≤ d' i)
      rw [abs_le]
      constructor <;> linarith [(abs_le.1 (hw i)).1, (abs_le.1 (hw' i)).2]
    by_cases hiv : i = v
    · subst hiv
      have a1 : (d₁ i : ℝ) ≤ d i := by exact_mod_cast (by omega : d₁ i ≤ d i)
      have a2 : (d' i : ℝ) ≤ d₁ i := by exact_mod_cast (by omega : d' i ≤ d₁ i)
      rw [abs_le]
      constructor <;> linarith [(abs_le.1 (hw' i)).1, (abs_le.1 (hw i)).2]
    rw [h1o i hiu hiv]; exact hw i
  obtain ⟨hne₁, hF₁⟩ := hstep d d₁ u v hmean hw hw₁ hs hne
  have hlt : l1 d₁ d' < n := by
    rw [← hn]
    refine sum_lt_sum (fun i _ => ?_) ⟨u, mem_univ u, by rw [h1u]; push_cast; omega⟩
    by_cases hiu : i = u
    · subst hiu; rw [h1u]; push_cast; omega
    by_cases hiv : i = v
    · subst hiv; rw [h1v]; omega
    rw [h1o i hiu hiv]
  obtain ⟨hne', hF'⟩ := ih (l1 d₁ d') hlt d₁ d' rfl (hs.meanDeg.trans hmean) (hs.degSum.trans hsum)
    hw₁ hw' (fun i => by
      rw [← hpar i]
      by_cases hiu : i = u
      · subst hiu; rw [h1u]; omega
      by_cases hiv : i = v
      · subst hiv; rw [h1v]; omega
      rw [h1o i hiu hiv]) hne₁
  refine ⟨hne', ?_⟩
  have h2 : F d' - F d = (F d' - F d₁) + (F d₁ - F d) := by ring
  rw [h2]
  refine (abs_add_le _ _).trans ((add_le_add hF' hF₁).trans ?_)
  have h3 : (l1 d₁ d' : ℝ) + 1 ≤ n := by exact_mod_cast hlt
  nlinarith

end Lemma48

/-! ### Equation (4.22) -/

section Normal

open StsV4.Partial (Typical.h Typical.deg Typical.T1 Typical.Event)
open StsV4.PathFlips (Level density)

variable {l : ℕ}

open Classical in
/-- The lists in the window (4.1) for packings with `l` blocks: the sum is `D = N (N - 1) - 6 l`, the
parity is that of `N - 1`, and `|d_i - h| ≤ c √(h log N)`. -/
noncomputable def lists (N l : ℕ) (c : ℝ) : Finset (Fin N → ℕ) :=
  (parityLists N (N * (N - 1) - 6 * l) ((N - 1) % 2)).filter fun d =>
    ∀ i, |(d i : ℝ) - Typical.h N l| ≤ c * √(Typical.h N l * Real.log N)

lemma mem_lists {c : ℝ} {d : Fin N → ℕ} : d ∈ lists N l c ↔
    (∑ i, d i = N * (N - 1) - 6 * l ∧ ∀ i, d i % 2 = (N - 1) % 2) ∧
      ∀ i, |(d i : ℝ) - Typical.h N l| ≤ c * √(Typical.h N l * Real.log N) := by
  rw [lists, mem_filter, mem_parityLists]

lemma six_le (hN : 2 ≤ N) (hh : 0 < Typical.h N l) : 6 * l ≤ N * (N - 1) := by
  have h1 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (0 : ℝ) < N - 1 := by linarith
  have h3 : 0 < density N l := pos_of_mul_pos_left hh h2.le
  unfold density at h3
  have h4 : (l : ℝ) / ((N : ℝ) * (N - 1) / 6) < 1 := by linarith
  rw [div_lt_one (by positivity)] at h4
  have h5 : (6 * l : ℝ) ≤ N * (N - 1) := by linarith
  have h6 : (((N - 1 : ℕ)) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [← h6] at h5
  exact_mod_cast h5

/-- `N h = N (N - 1) - 6 l`. -/
lemma mul_h (hN : 2 ≤ N) (h6 : 6 * l ≤ N * (N - 1)) :
    (N : ℝ) * Typical.h N l = ((N * (N - 1) - 6 * l : ℕ) : ℝ) := by
  have h1 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (0 : ℝ) < N - 1 := by linarith
  rw [Nat.cast_sub h6, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N)]
  unfold Typical.h density
  push_cast
  field_simp

lemma mean_of_lists {c : ℝ} (hN : 2 ≤ N) (h6 : 6 * l ≤ N * (N - 1)) {d : Fin N → ℕ}
    (hd : d ∈ lists N l c) : degSum d = N * Typical.h N l ∧ meanDeg d = Typical.h N l := by
  have h1 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : degSum d = N * Typical.h N l := by
    rw [mul_h hN h6, ← (mem_lists.1 hd).1.1, degSum]; push_cast; rfl
  refine ⟨h2, ?_⟩
  rw [meanDeg, h2, Fintype.card_fin]; field_simp

lemma deg_eq (P : Level N l) (i : Fin N) : Typical.deg P i = leaveDeg P.val i := by
  rw [StsV4.Pinning.Concentration.deg_eq_freeDeg, freeDeg_bot]

lemma mem_cls' {d : Fin N → ℕ} {P : Level N l} : P ∈ cls l d ↔ (fun i => leaveDeg P.val i) = d := by
  rw [mem_cls, funext_iff]
  refine forall_congr' fun i => ?_
  rw [deg_eq]; exact Nat.cast_inj

/-- The degree list of a packing that satisfies (T1) is in the window. -/
lemma list_of_T1 {c : ℝ} {P : Level N l} (hP : Typical.T1 c P) :
    (fun i => leaveDeg P.val i) ∈ lists N l c := by
  have hp := (Interop.packing_iff _).2 P.2.1
  refine mem_lists.2 ⟨⟨?_, fun i => ?_⟩, fun i => ?_⟩
  · have h1 := sum_leaveDeg_add hp
    rw [Fintype.card_fin, P.2.2] at h1
    omega
  · have h1 := leaveDeg_add hp i
    rw [Fintype.card_fin] at h1
    omega
  · have h1 := hP i
    rwa [deg_eq] at h1

/-- The classes `Ω(d)` in terms of the packings with `l` blocks. -/
lemma card_host_eq {c : ℝ} (h6 : 6 * l ≤ N * (N - 1)) {d : Fin N → ℕ} (hd : d ∈ lists N l c)
    (hne : (host (⊥ : SimpleGraph (Fin N)) d).Nonempty) :
    (host (⊥ : SimpleGraph (Fin N)) d).card = (cls l d).card := by
  classical
  obtain ⟨P₀, h0⟩ := hne
  have h1 := card_of_mem_host h0
  have h2 := (mem_lists.1 hd).1.1
  obtain rfl : P₀.card = l := by omega
  have := StsV4.Pinning.Concentration.exists_level h0 fun _ => True
  simpa using this

/-- The probability of a degree list, in terms of the class. -/
lemma degreeProb_eq (δ : Fin N → ℕ) : PalomarStsV4.degreeProb N l δ =
    ((cls l δ).card : ℝ) / StsV4.Partial.Rare.count N l := by
  rw [PalomarStsV4.degreeProb, StsV4.Partial.Rare.challenge_count]
  congr 2
  let e : {P : PalomarStsV4.PartialSTS N l // ∀ v, PalomarStsV4.leaveDeg P.1 v = δ v} ≃
      {P : Level N l // P ∈ cls l δ} :=
    (Interop.challengeEquiv N l).subtypeEquiv fun P => by
      rw [mem_cls', funext_iff]; rfl
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

open Classical in
/-- The number of packings with a list in the window. -/
lemma window_count [Nonempty (Level N l)] {C c ν : ℝ} (hcC : C ≤ c)
    (hν : StsV4.Prob.Finite.uProb (fun P : Level N l => ¬Typical.T1 C P) ≤ ν) :
    (1 - ν) * StsV4.Partial.Rare.count N l ≤ ∑ d ∈ lists N l c, ((cls l d).card : ℝ) ∧
      ∑ d ∈ lists N l c, ((cls l d).card : ℝ) ≤ StsV4.Partial.Rare.count N l := by
  set f : Level N l → Fin N → ℕ := fun P i => leaveDeg P.val i with hf
  set A : Finset (Level N l) := univ.filter fun P => f P ∈ lists N l c with hA
  have hSf : ∑ d ∈ lists N l c, ((cls l d).card : ℝ) = (A.card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (s := A) (f := f) (t := lists N l c)
      fun P hP => (mem_filter.1 hP).2]
    push_cast
    refine sum_congr rfl fun d hd => ?_
    congr 2
    ext P
    rw [mem_cls', mem_filter, mem_filter]
    constructor
    · intro h2
      exact ⟨⟨mem_univ _, by rw [show f P = d from h2]; exact hd⟩, h2⟩
    · exact fun h2 => h2.2
  rw [hSf]
  have hc0 : (0 : ℝ) < Fintype.card (Level N l) := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, by rw [StsV4.Partial.Rare.count]; exact_mod_cast card_le_univ _⟩
  rw [StsV4.Prob.Finite.prob_card, div_le_iff₀ hc0] at hν
  have e1 : (univ : Finset (Level N l)) ⊆ A ∪ univ.filter fun P => ¬Typical.T1 C P := by
    intro P _
    rw [mem_union, hA, mem_filter, mem_filter]
    by_cases h : Typical.T1 C P
    · exact Or.inl ⟨mem_univ _, list_of_T1 fun i => (h i).trans
        (mul_le_mul_of_nonneg_right hcC (Real.sqrt_nonneg _))⟩
    · exact Or.inr ⟨mem_univ _, h⟩
  have e2 := (Nat.cast_le (α := ℝ)).2 ((card_le_card e1).trans (card_union_le _ _))
  rw [card_univ, Nat.cast_add] at e2
  rw [StsV4.Partial.Rare.count]
  have e3 : ((univ.filter fun P : Level N l => ¬Typical.T1 C P).card : ℝ) ≤
      ν * Fintype.card (Level N l) := by convert hν
  linarith

/-- The arithmetic at the end of the proof of (4.22). -/
lemma squeeze {η ν ε S cnt x : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hηε : η ≤ ε / 4)
    (hν2 : ν ≤ 1 / 2) (hν3 : ν ≤ ε / 2) (hcnt : 0 < cnt) (h1 : (1 - ν) * cnt ≤ S) (h2 : S ≤ cnt)
    (up : x ≤ Real.exp η * S) (lo : Real.exp (-η) * S ≤ x) : |x / cnt - 1| ≤ ε := by
  have habs := Real.abs_exp_sub_one_le (x := η) (by rwa [abs_of_pos hη0])
  have habs' := Real.abs_exp_sub_one_le (x := -η) (by rwa [abs_neg, abs_of_pos hη0])
  rw [abs_of_pos hη0] at habs
  rw [abs_neg, abs_of_pos hη0] at habs'
  have hexp1 : Real.exp η ≤ 1 + 2 * η := by linarith [(abs_le.1 habs).2]
  have hexp2 : 1 - 2 * η ≤ Real.exp (-η) := by linarith [(abs_le.1 habs').1]
  have hS0 : 0 ≤ S := le_trans (mul_nonneg (by linarith) hcnt.le) h1
  have hpos := Real.exp_pos (-η)
  rw [abs_le]
  constructor
  · have h3 : 1 - ε ≤ x / cnt := by
      rw [le_div_iff₀ hcnt]
      refine le_trans ?_ lo
      have h4 : (1 - 2 * η) * S ≤ Real.exp (-η) * S := mul_le_mul_of_nonneg_right hexp2 hS0
      have h5 : S - 2 * η * cnt ≤ (1 - 2 * η) * S := by nlinarith
      nlinarith
    linarith
  · have h3 : x / cnt ≤ 1 + ε := by
      rw [div_le_iff₀ hcnt]
      refine up.trans ?_
      have h4 : Real.exp η * S ≤ (1 + 2 * η) * cnt :=
        mul_le_mul hexp1 h2 hS0 (by linarith)
      nlinarith
    linarith

/-- **Equation (4.22).** Let `0 < κ < 1/3` and `h ≍ N^κ`. If the constant `c` of the window is large
enough, then uniformly over all lists `δ` in the window
`ℙ_l(d = δ) = (1 + o(1)) Υ(δ) / ∑_d Υ(d)`, where `d` runs over all lists in the window. In particular all
these classes are nonempty. -/
theorem normalized {κ A₁ A₂ : ℝ} (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c ≥ c₀, ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l : ℕ,
      A₁ * (N : ℝ) ^ κ ≤ Typical.h N l → Typical.h N l ≤ A₂ * (N : ℝ) ^ κ → ∀ δ ∈ lists N l c,
        0 < PalomarStsV4.degreeProb N l δ ∧
          |PalomarStsV4.degreeProb N l δ * ((∑ d ∈ lists N l c, Ups d) / Ups δ) - 1| ≤ ε := by
  classical
  have hκ' : 0 < κ / 2 := by linarith
  obtain ⟨C, N₁, hC0, htyp⟩ := StsV4.Partial.Typical.typical (κ / 2) 1 hκ' one_pos
  refine ⟨max C 1, le_max_right _ _, fun c hc ε hε => ?_⟩
  have hcC : C ≤ c := (le_max_left _ _).trans hc
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  obtain ⟨C₈, N₂, hC₈, h48⟩ := lemma_4_8 h0 h1 hA₁ hA₂ hc1
  obtain ⟨N₃, hrare⟩ := StsV4.Partial.Rare.rare hκ' (by linarith) 0
  set η₀ := min (ε / 4) 1 with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  obtain ⟨N₄, hlarge⟩ := large h0 h1 hA₁ hA₂ ((2 * c * C₈ + 1) / η₀) 2
  obtain ⟨N₅, hthin⟩ := thin h0 h1 hA₁ hA₂ hc1 0 le_rfl
  have hpow : ∀ᶠ N : ℕ in Filter.atTop, 1 / A₁ ≤ (N : ℝ) ^ (κ / 2) :=
    ((tendsto_rpow_atTop hκ').comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop _)
  set c₁ := 4 + 2 * Real.exp 1 * Real.exp 1 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  obtain ⟨N₆, hN₆⟩ := Filter.eventually_atTop.1 (hpow.and
    (tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (2 * c₁ / min ε 1))))
  refine ⟨max N₁ (max N₂ (max N₃ (max N₄ (max N₅ N₆)))), fun N hN l hlo hhi δ hδ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hN
  obtain ⟨j1, j2⟩ := hN₆ N g6
  obtain ⟨hN4, hthin'⟩ := hthin N g5
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNκ : (N : ℝ) ^ (κ / 2) ≤ Typical.h N l := by
    refine le_trans ?_ hlo
    have e1 : (N : ℝ) ^ κ = (N : ℝ) ^ (κ / 2) * (N : ℝ) ^ (κ / 2) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    rw [e1]
    have e2 : 1 ≤ A₁ * (N : ℝ) ^ (κ / 2) := by rwa [div_le_iff₀' hA₁] at j1
    have e3 : 0 ≤ (N : ℝ) ^ (κ / 2) := by positivity
    nlinarith
  have hh0 : 0 < Typical.h N l := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hNκ
  have h6 := six_le (by omega) hh0
  have hne : Nonempty (Level N l) := (hrare N g3 l (by
    unfold StsV4.Partial.Rare.High
    have : 0 < (N : ℝ) ^ (κ / 2) := Real.rpow_pos_of_pos hN0 _
    linarith)).1
  have htyp' := htyp N g1 l hNκ
  set h := Typical.h N l with hh
  -- lists in the window
  have hmean : ∀ d ∈ lists N l c, meanDeg d = h := fun d hd => (mean_of_lists (by omega) h6 hd).2
  have hwin : ∀ d ∈ lists N l c, Win κ A₁ A₂ c d := fun d hd =>
    ⟨by rw [hmean d hd]; exact hlo, by rw [hmean d hd]; exact hhi,
      by rw [hmean d hd]; exact (mem_lists.1 hd).2⟩
  -- the number of packings in the window
  set cnt := StsV4.Partial.Rare.count N l with hcnt
  have hcnt0 : 0 < cnt := by rw [hcnt, StsV4.Partial.Rare.count]; exact_mod_cast Fintype.card_pos
  set S := ∑ d ∈ lists N l c, ((cls l d).card : ℝ) with hS
  set ν := c₁ * (N : ℝ)⁻¹ with hν
  obtain ⟨hSge, hSle⟩ := window_count (N := N) (l := l) (ν := ν) hcC (by
    refine (StsV4.Partial.Typical.prob_mono fun P hP hE => hP hE.1).trans (htyp'.trans (le_of_eq ?_))
    rw [hν, Real.rpow_neg_one])
  rw [← hS, ← hcnt] at hSge hSle
  have hν1 : ν ≤ min ε 1 / 2 := by
    have : 0 < min ε 1 := by positivity
    rw [hν, mul_inv_le_iff₀ hN0]
    have j2' : 2 * c₁ / min ε 1 ≤ N := j2
    rw [div_le_iff₀ this] at j2'
    linarith
  have hν2 : ν ≤ 1 / 2 := hν1.trans (by have := min_le_right ε 1; linarith)
  have hν3 : ν ≤ ε / 2 := hν1.trans (by have := min_le_left ε 1; linarith)
  have hS0 : 0 < S := lt_of_lt_of_le (mul_pos (by linarith) hcnt0) hSge
  -- a nonempty class
  obtain ⟨d₀, hd₀, hne₀⟩ : ∃ d₀ ∈ lists N l c, (host (⊥ : SimpleGraph (Fin N)) d₀).Nonempty := by
    by_contra hcon
    push Not at hcon
    have : S = 0 := sum_eq_zero fun d hd => by
      rw [Nat.cast_eq_zero, card_eq_zero]
      refine eq_empty_of_forall_notMem fun P hP => ?_
      have h2 := (mem_host_iff (d := d) P).2 hP
      rw [hcon d hd] at h2
      exact absurd h2 (notMem_empty _)
    linarith
  -- telescoping
  obtain ⟨-, k2, k3⟩ := hlarge N g4 h hlo hhi
  have HH := (hthin' δ (hwin δ hδ)).1
  rw [hmean δ hδ] at HH
  have hL := HH.log1
  have hh1 := HH.h1
  set L := Real.log N with hLd
  set e := C₈ * (L * (h / N) ^ 2) with he
  have he0 : 0 ≤ e := by positivity
  set ρ := c * √(h * L) with hρ
  have tel : ∀ d ∈ lists N l c, ∀ d' ∈ lists N l c, (host (⊥ : SimpleGraph (Fin N)) d).Nonempty →
      (host (⊥ : SimpleGraph (Fin N)) d').Nonempty ∧ |F d' - F d| ≤ η₀ := by
    intro d hd d' hd' hned
    have hw := (mem_lists.1 hd).2
    have hw' := (mem_lists.1 hd').2
    obtain ⟨t1, t2⟩ := telescope (h := h) (ρ := ρ) (e := e) he0 (by
      intro d d' u v hm hw hw' hs hne
      have hm' := hs.meanDeg.trans hm
      obtain ⟨r1, r2⟩ := h48 N g2 d d' u v ⟨by rw [hm]; exact hlo, by rw [hm]; exact hhi,
        by rw [hm]; exact hw⟩ ⟨by rw [hm']; exact hlo, by rw [hm']; exact hhi,
        by rw [hm']; exact hw'⟩ hs hne
      refine ⟨r1, ?_⟩
      rw [hm, Real.log_div (by exact_mod_cast r1.card_pos.ne') (by exact_mod_cast hne.card_pos.ne')] at r2
      refine le_trans (le_of_eq ?_) r2
      congr 1
      unfold F
      ring) _ d d' rfl (hmean d hd)
      ((mean_of_lists (by omega) h6 hd).1.trans (mean_of_lists (by omega) h6 hd').1.symm) hw hw'
      (fun i => ((mem_lists.1 hd).1.2 i).trans ((mem_lists.1 hd').1.2 i).symm) hned
    refine ⟨t1, t2.trans ?_⟩
    have b1 : (l1 d d' : ℝ) ≤ N * (2 * ρ) := by
      unfold l1
      rw [Nat.cast_sum]
      calc _ ≤ ∑ _i : Fin N, 2 * ρ := sum_le_sum fun i _ => by
            rw [Nat.cast_natAbs]
            push_cast
            have a1 := abs_le.1 (hw i)
            have a2 := abs_le.1 (hw' i)
            rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have b2 : √(h * L) ≤ h * L := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have : 1 ≤ h * L := one_le_mul_of_one_le_of_one_le hh1 hL
      nlinarith
    calc (l1 d d' : ℝ) * e ≤ N * (2 * (c * (h * L))) * e := by
          refine mul_le_mul_of_nonneg_right (b1.trans ?_) he0
          rw [hρ]; gcongr
      _ = 2 * c * C₈ * (h ^ 3 * L ^ 2) / N := by rw [he]; field_simp
      _ ≤ η₀ := by
          rw [div_le_iff₀ hN0]
          have b3 : (2 * c * C₈ + 1) / η₀ * h ^ 3 * L ^ 2 * η₀ ≤ N * η₀ :=
            mul_le_mul_of_nonneg_right k3 hη₀0.le
          have b4 : (2 * c * C₈ + 1) / η₀ * h ^ 3 * L ^ 2 * η₀ =
              (2 * c * C₈ + 1) * (h ^ 3 * L ^ 2) := by field_simp
          have b5 : 0 ≤ h ^ 3 * L ^ 2 := by positivity
          nlinarith
  have hall : ∀ d ∈ lists N l c, (host (⊥ : SimpleGraph (Fin N)) d).Nonempty := fun d hd =>
    (tel d₀ hd₀ d hd hne₀).1
  -- the size of a class
  have hsize : ∀ d ∈ lists N l c, ((cls l d).card : ℝ) = Real.exp (F d) * Ups d := by
    intro d hd
    have h2 := hall d hd
    have h3 : (0 : ℝ) < (host (⊥ : SimpleGraph (Fin N)) d).card := by exact_mod_cast h2.card_pos
    rw [← card_host_eq h6 hd h2, F, Real.exp_sub, Real.exp_log h3, Real.exp_log (Ups_pos d)]
    have := Ups_pos d
    field_simp
  have hη1 : η₀ ≤ 1 := min_le_right _ _
  have hηε : η₀ ≤ ε / 4 := min_le_left _ _
  set T := ∑ d ∈ lists N l c, Ups d with hT
  have up : Real.exp (F δ) * T ≤ Real.exp η₀ * S := by
    rw [hT, hS, mul_sum, mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [hsize d hd, ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Ups_pos d).le
    linarith [(abs_le.1 (tel δ hδ d hd (hall δ hδ)).2).1]
  have lo : Real.exp (-η₀) * S ≤ Real.exp (F δ) * T := by
    rw [hT, hS, mul_sum, mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [hsize d hd, ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Ups_pos d).le
    linarith [(abs_le.1 (tel δ hδ d hd (hall δ hδ)).2).2]
  have hδ0 := Ups_pos δ
  rw [degreeProb_eq, ← hcnt, hsize δ hδ]
  refine ⟨by positivity, ?_⟩
  have e1 : Real.exp (F δ) * Ups δ / cnt * (T / Ups δ) = Real.exp (F δ) * T / cnt := by field_simp
  rw [e1]
  exact squeeze hη₀0 hη1 hηε hν2 hν3 hcnt0 hSge hSle up lo

end Normal

end StsV4.Pinning.Ratio

end
