/-
Le Chen. The line reader. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.LineInput.Product
public import TetrominoDeposition.Shells.PassageAgreement.Closure

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells

open Graphical

/-- All three conjuncts of the S0 line reader. -/
theorem lineInput.{u} : LineInput.{u} :=
  ⟨passageAgreement,cuttingPlanarity,fun _ _ _ _ _ _ _ _ h => LineInput.stored_pair h⟩

end TetrominoDeposition.Shells
