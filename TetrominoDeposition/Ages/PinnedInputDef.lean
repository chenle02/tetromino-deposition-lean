/-
Le Chen. The pinned, untilted input and its adjacent increments. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

open Cell

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

def pinScore (u z : ℝ) (x : ℤ) (ω : Ω) : ℝ :=
  X.score 0 z u x ω - X.score 0 z u 0 ω

lemma score_diff (a p u : ℝ) (i : ℤ) (ω : Ω) :
    X.score a p u (i+1) ω - X.score a p u i ω = X.gradient a p u i ω - u := by
  simp only [score, gradient, bond, scores, mul_add, mul_div_cancel₀ _ X.d_pos.ne']
  ring

end TetrominoDeposition.Ages.Diagram
