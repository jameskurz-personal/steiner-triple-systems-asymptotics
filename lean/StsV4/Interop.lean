module

public import StsV4.Defs
public import StsV4.PathFlips
public import StsV4.SecondOrderSystem
public import StsV4.PalomarDefs

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

noncomputable section
namespace StsV4.Interop

open PathFlips Filter Topology Real Finset
open scoped Classical

variable {N l : ℕ}

theorem packing_iff (P : Blocks N) : IsPacking P ↔ Packing P := by
  exact ⟨fun h => ⟨h.1, fun t ht s hs x u hxu => h.2 x u hxu t ht s hs⟩,
    fun h => ⟨h.1, fun x u hxu t ht s hs => h.2 t ht s hs x u hxu⟩⟩

def levelEquiv (N l : ℕ) : PartialSTS N l ≃ Level N l :=
  Equiv.subtypeEquivRight fun P => and_congr_left' (packing_iff P)

def challengeEquiv (N l : ℕ) : PalomarStsV4.PartialSTS N l ≃ Level N l :=
  levelEquiv N l

theorem card_blocks (P : PartialSTS N l) : (levelEquiv N l P).val.card = P.val.card := rfl

theorem count (N l : ℕ) : PalomarStsV4.partialStsCount N l = Nat.card (Level N l) := by
  rw [← Nat.card_congr (challengeEquiv N l), Nat.card_eq_fintype_card]
  rfl

theorem edges (P : PartialSTS N l) :
    PalomarStsV4.leaveEdges P.val = leaveEdges (levelEquiv N l P).val := rfl

theorem degree (P : PartialSTS N l) (i : Fin N) :
    PalomarStsV4.leaveDeg P.val i = leaveDeg (levelEquiv N l P).val i := rfl

theorem leave_indicator (P : PartialSTS N l) {i j : Fin N} (h : i ≠ j) :
    leave (pair i j h) (levelEquiv N l P) =
      if s(i,j) ∈ leaveEdges P.val then 1 else 0 := by
  rw [leave_pair]
  have e : s(i,j) ∈ leaveEdges P.val ↔ ¬covered (levelEquiv N l P).val i j := by
    rw [leaveEdges, SimpleGraph.mem_edgeFinset]
    change (i ≠ j ∧ ∀ b ∈ P.val, ¬(i ∈ b ∧ j ∈ b)) ↔ ¬covered P.val i j
    simp [h, covered]
  simp only [e, ite_not]

theorem degree_sum (P : PartialSTS N l) (i : Fin N) :
    (∑ j : Fin N, if h : i ≠ j then leave (pair i j h) (levelEquiv N l P) else 0) =
      (leaveDeg P.val i : ℝ) := by
  have e (j : Fin N) : (if h : i ≠ j then leave (pair i j h) (levelEquiv N l P) else 0) =
      if (leaveGraph P.val).Adj i j then 1 else 0 := by
    by_cases h : i = j
    · simp [h]
    simp [h, leave_indicator, leaveEdges]
  simp_rw [e]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [leaveDeg, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext
  simp

theorem density_eq (N l : ℕ) :
    density N l = 1 - l / PalomarStsV4.blockBound N := rfl

theorem c₁_eq : PalomarStsV4.c₁ = SecondOrder.c₁ := rfl
theorem c₂_eq : PalomarStsV4.c₂ = SecondOrder.c₂ := by
  funext q
  simp [PalomarStsV4.c₂, SecondOrder.c₂]

theorem f_eq : PalomarStsV4.fFun = SecondOrder.f := rfl

theorem g_eq {q : ℝ} (h : 0 ≤ q) (u : q < 1) :
    PalomarStsV4.gFun q = SecondOrder.g q := by
  unfold PalomarStsV4.gFun SecondOrder.g SecondOrder.regular
  rw [show 1-q^2 = (1+q)*(1-q) by ring, log_mul (by positivity) (by linarith)]
  ring

theorem endpoint : Tendsto (fun ε => PalomarStsV4.gFun (1-ε) - log ε)
    (𝓝[>] (0 : ℝ)) (𝓝 (log 2 - 11/72)) := by
  apply SecondOrder.g_limit.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε h h'
  change 0 < ε at h
  change ε < 1 at h'
  rw [g_eq (by linarith) (by linarith)]

end StsV4.Interop
end
end
