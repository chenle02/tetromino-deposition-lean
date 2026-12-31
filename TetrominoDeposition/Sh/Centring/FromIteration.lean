/-
Le Chen. P:sh-chord. Assemble the four estimates from the precise A4c clauses. Book,
Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Bias
public import TetrominoDeposition.Sh.Centring.Transfer
public import TetrominoDeposition.Sh.Centring.Strict

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring

open Graphical Cell Cell.Chord

universe w

/-- The canonical marked record has type in universe zero. The original
model is used for the mean clause at level w. -/
theorem fromIteration (small : MarkStripIteration.{0}) (all : MarkStripIteration.{w}) :
    Centring.{w} := by
  have join₀ : MarkJoinDeficit.{0} := deficit small
  have join : MarkJoinDeficit.{w} := deficit small
  exact ⟨mean all,join,bias join,strict (mean small) (bias join₀)⟩

end TetrominoDeposition.Sh.Link.Centring
