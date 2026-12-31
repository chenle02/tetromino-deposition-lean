/-
Le Chen. Strips away from the occupied sites. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Trace

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

variable {n : ℕ}

/-- Exchange the full complement, with both marks, on an open-left strip. -/
def OffTrace (a L : ℝ) (D : Fin n → Finset ℤ) (u : ℝ) (i : ℤ) : Prop :=
  ∃ j : Fin n, u ∈ Ioc (a + (j.val:ℝ)*L) (a + ((j.val+1:ℕ):ℝ)*L) ∧ i ∉ D j

end TetrominoDeposition.Shells.Selected
