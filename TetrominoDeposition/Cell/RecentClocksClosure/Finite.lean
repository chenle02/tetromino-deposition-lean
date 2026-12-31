/-
Le Chen. Two finite starts with arbitrary real ages on the original clocks.
-/
module

public import TetrominoDeposition.Cell.RecentClocksClosure.Units
public import TetrominoDeposition.Ages.OutputVariation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.Recent

open Ages Graphical Endgame

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (X : Diagram Ω)

lemma finite (line : LineInput.{u}) (t r : Time) (hr : r ≤ t) (i : ℤ) :
    (X.d * ∫ ω,
      |bond (scores (X.N ω) (marks (X.B ω))) (initialWindow t) 0 i -
        bond (scores (X.N ω) (marks (X.B ω))) (moveWindow (t-r) (initialWindow r)) 0 i|
        ∂X.law) = X.ageDistance 0 ((X.α : ℝ)*t) ((X.α : ℝ)*r) := by
  let T := (X.α : ℝ) * r
  let z := (X.α : ℝ) * ((t-r : Time) : ℝ)
  have he : z + T = (X.α : ℝ) * t := by
    dsimp only [z, T]
    rw [NNReal.coe_sub hr, ← mul_add, sub_add_cancel]
  have h := X.changed_edge line 0 T z i
  rw [add_comm T z, he] at h
  refine Eq.trans ?_ h
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ ?_)
  intro ω
  have hdiff :
      X.changedScore 0 T z (i+1) ω - X.changedScore 0 T z i ω =
        X.gradient 0 (z+T) 0 i ω - X.gradient z T 0 i ω := by
    unfold Diagram.changedScore
    linarith only [X.score_diff 0 (z+T) 0 i ω, X.score_diff z T 0 i ω]
  dsimp only
  rw [hdiff, he, first_gradient, gradient_eq X (t-r) r, ← mul_sub, abs_mul,
    abs_of_pos X.d_pos]

end TetrominoDeposition.Cell.Recent
