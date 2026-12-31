/-
Le Chen. The common speed on the line, its mean formula and its response to tilt. Book,
Chapter 4.
-/
module

public import TetrominoDeposition.Cell.SpeedConvex

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

def opposite : EndFixed → EndFixed
  | .input => .output
  | .output => .input

lemma opposite_candidate {n : Counts} (hn : good n) (hd : exactDepth n)
    (m : Marks) (w : Window) (side : EndFixed) (u : ℝ) :
    ∃ x : ℤ, |x| ≤ 4 * (scoreDepth n 0 w side : ℤ) ∧
      lineScore n m 0 w side u ≤ lineScore n m x w (opposite side) u := by
  let x := (scores n m 0 w side u).2
  have he : x ∈ winners n m 0 w side u := (least_winner hn hd).1
  obtain ⟨q,hq,_⟩ := he
  refine ⟨x,(bound_choice hn hd hq).1,?_⟩
  have hl := winning_leg hn hd m w 0 side u
  cases side
  · simp only [EndFixed.start,EndFixed.finish,zero_add] at hl
    exact hl.to_input (v:=w) hn hd
  · simp only [EndFixed.start,EndFixed.finish,zero_add] at hl
    exact hl.to_output (v:=w) hn hd

end TetrominoDeposition.Cell
