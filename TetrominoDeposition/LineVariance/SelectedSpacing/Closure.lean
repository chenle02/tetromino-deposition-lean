/-
Le Chen. T:line-variance, L:jar-spacing. L:jar-spacing, probability part with M = 2.
-/
module

public import TetrominoDeposition.LineVariance.SelectedSpacing.Control
public import TetrominoDeposition.LineVariance.SelectedSpacing.Mass

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.LineVariance.SelectedSpacing

open Graphical

universe u

/-- One list event and the two exact insertion masses. -/
theorem jarSpacing : JarSpacing.{u} :=
  ⟨listControl, windowRecords, extraMass⟩

end TetrominoDeposition.LineVariance.SelectedSpacing
