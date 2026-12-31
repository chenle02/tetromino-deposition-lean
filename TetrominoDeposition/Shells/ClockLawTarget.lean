/-
Le Chen. Fresh regions and association for the stored axis. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.AxisShiftTarget
public import TetrominoDeposition.Shells.Diameter.Regions

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Shells

open Graphical (Counts)

/-- H03. The two stored halves of the marked clocks have the law asked for by the
diameter argument, for every fraction. Functions of the launches in regions that are
disjoint up to time faces are independent. Two events increasing under insertion in
a region with finitely many sites are positively associated, also when the second
depends on the clocks outside. The region can lie on both sides of time zero. -/
def ClockLawSupply.{u} : Prop :=
  AxisShift.{u} →
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
    let h := Cell.stored N B
    Diameter.ClockLaw ((P.prod P).map (Prod.map h h))

end TetrominoDeposition.Shells
