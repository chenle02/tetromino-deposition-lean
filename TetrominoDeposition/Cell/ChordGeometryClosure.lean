/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.MarginClosure
public import TetrominoDeposition.Cell.InnerComparisonClosure
public import TetrominoDeposition.Cell.WidthOrder
public import TetrominoDeposition.Cell.WidthConcave

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem chordWidth : ChordWidth := by
  intro v hv hf a w _ hw D s e hs he S
  exact ⟨allowed_interval hv hf hw hs he,
    fun _ h => displacement_bound hv hf hw hs he h,
    width_lower hv hf hw hs he,width_upper hv hf hw hs he,
    fun _ h => width_scale hv hf hw hs he h,
    fun _ _ h h' => width_mono hv hf hw hs he h h',
    width_concave hv hf hw hs⟩

theorem chordGeometry : ChordGeometry.{v} :=
  ⟨chordMargin,chordWidth,innerComparison⟩

end TetrominoDeposition.Cell
