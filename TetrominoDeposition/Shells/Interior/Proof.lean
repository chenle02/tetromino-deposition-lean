/-
Le Chen. The four interior estimates on the marked line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.InteriorMain
public import TetrominoDeposition.Shells.Interior.FlowProof
public import TetrominoDeposition.Shells.Interior.BandProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)

universe u

/-- Midpoint covers, two-copy separation, decay for close disjoint
paths and meetings inside a cylinder on the ordinary marked line. -/
theorem conditionalInterior : ConditionalInterior.{u} :=
  interior_main bandFlow bandTransfers

end TetrominoDeposition.Shells.Interior
