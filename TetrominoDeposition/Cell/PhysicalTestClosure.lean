/-
Le Chen. Three tests at zero slope in physical units. Book, Chapters 14, 15 and 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalTestAllowance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Ages Shells.Variables

open PhysicalTest

universe u

/-- The three tests at zero slope, with common constants chosen before
the clocks. The first conclusion has the exact type used by directions. -/
theorem physicalTestBridge : PhysicalTestBridge.{u} := by
  intro α hα a ha hi
  have H := allowance hα ha hi
  refine ⟨?_,H⟩
  obtain ⟨η,A,_,_,hη,hA,_,_,hs⟩ := H
  refine ⟨η,A,hη,hA,?_⟩
  intro Ω _ P _ N M hcl v d t h K ht hh₀ hh₁ hK htest
  exact (hs Ω P N M hcl t h K ht hh₀ hh₁ hK htest).1

end TetrominoDeposition.Cell
