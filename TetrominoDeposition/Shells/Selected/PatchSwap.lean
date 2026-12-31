/-
Le Chen. The exchange of marked prefixes preserves regularity and all launch times. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchTotal
public import TetrominoDeposition.Shells.Selected.PatchMarks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Graphical (Time)
open Cell (RecordZ splice halfSwap)

variable {x y : RecordZ}

lemma patch_splice (h : SafePair x y) (b : ℤ → Time) :
    GoodHalf (splice (patchHorizon b) x y) ∧
      ∀ t z, HalfJump (splice (patchHorizon b) x y) t z ↔
        if t ≤ b z.1 then HalfJump y t z else HalfJump x t z := by
  obtain ⟨n,u,hn,rfl⟩ := h.1
  obtain ⟨m,v,hm,rfl⟩ := h.2.1
  have hp := patchCounts_regular hn hm (patch_apart hn hm h) b
  rw [patchMarks hn hm u v b]
  refine ⟨⟨_,_,hp,rfl⟩,?_⟩
  intro t z
  rw [patch_jump hp,patchCounts_ring hn hm,patch_jump hn,patch_jump hm]
  by_cases hh : t ≤ b z.1
  · simp only [ite_eq_left hh]
    apply and_congr_right
    intro hr
    have hl := hr.2.trans_le ((hm z.1).2.1 hh)
    rw [patchCounts_left hn hm b z.1 hr.1,ite_eq_left hh]
    simp only [patchBits,patchWord,ite_eq_left hl]
  simp only [ite_eq_right hh]
  apply and_congr_right
  intro hr
  have hl := (hn z.1).2.1.le_leftLim (lt_of_not_ge hh)
  rw [patchCounts_left hn hm b z.1 hr.1,ite_eq_right hh]
  simp only [patchBits,patchWord,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
    Nat.add_sub_cancel_left,Nat.add_sub_of_le hl]

lemma safe_halfSwap (h : SafePair x y) (b : ℤ → Time) :
    let q := halfSwap (patchHorizon b) (x,y)
    SafePair q.1 q.2 ∧
      (∀ t z, HalfJump q.1 t z ↔ if t ≤ b z.1 then HalfJump y t z else HalfJump x t z) ∧
      (∀ t z, HalfJump q.2 t z ↔ if t ≤ b z.1 then HalfJump x t z else HalfJump y t z) := by
  obtain ⟨hx,hh⟩ := patch_splice h b
  obtain ⟨hy,hk⟩ := patch_splice h.symm b
  refine ⟨⟨hx,hy,?_⟩,hh,hk⟩
  intro t z w hz hw
  replace hz := (hh t z).mp hz
  replace hw := (hk t w).mp hw
  split at hz <;> split at hw
  · exact h.2.2 t w z hw hz
  · have := h.2.1.unique hz hw
    subst w
    contradiction
  · have := h.1.unique hz hw
    subst w
    contradiction
  · exact h.2.2 t z w hz hw

end TetrominoDeposition.Shells.Selected
