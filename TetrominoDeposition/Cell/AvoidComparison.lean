/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidFull
public import TetrominoDeposition.Cell.RampMovement

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {F : ℤ → Set Time} {n : Counts} {b : Bits} {T s t r : Time}
  {y c : ℤ} {top : Bool} {l : List ℤ} {u : ℝ} {X Y : Counts × Bits}

lemma empty_ramp_le (side : Bool) (m z q d x u : ℝ) :
    d ≤ avoidRamp u side m z q d none ∧
      avoidRamp u side m z q d none ≤ max d (rampTail side m z q x) := by
  cases side
  · exact ⟨le_rfl,le_max_left _ _⟩
  exact ⟨le_max_left _ _,max_le_max le_rfl (le_max_right _ _)⟩

lemma avoid_compare (T : Time) (u : ℝ) (F : ℤ → Set Time)
    (side : Bool) (m z q : ℝ) (hx : good X.1) (hd : exactDepth X.1) (d : ℝ) :
    let J := avoidRamp u side m z q d (avoidBest T u F X)
    let G := rampTail side m z q (recordScore T u (X.1,marks X.2))
    d ≤ J ∧ J ≤ max d G ∧ (avoidPath T u X ∈ avoidFamily T F X → J = max d G) := by
  dsimp only
  have hs := avoid_best_spec hx T u F
  cases he : avoidBest T u F X with
  | none =>
    have hr := empty_ramp_le side m z q d (recordScore T u (X.1,marks X.2)) u
    refine ⟨hr.1,hr.2,fun h => ?_⟩
    rw [hs.1.mp he] at h
    exact h.elim
  | some k =>
    obtain ⟨hk,hm⟩ := hs.2 k he
    have hu := avoid_pay_le hx hd (avoid_family_route hx hk) u
    refine ⟨le_max_left _ _,max_le_max le_rfl (ramp_moves side m z q hu).1,fun h => ?_⟩
    have hl := hm.2 (mem_image_of_mem _ h)
    rw [(avoid_path_spec T u hx hd).2] at hl
    rw [avoidRamp,hu.antisymm hl]

end Chord

end TetrominoDeposition.Cell
