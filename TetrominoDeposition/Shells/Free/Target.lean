/-
Le Chen. A moment for the best score between bins with both times free. Book, Chapter 16.
Used.
-/
module

public import TetrominoDeposition.Shells.Free.Estimate
public import TetrominoDeposition.Shells.Diameter.Panels
public import TetrominoDeposition.Shells.Interior.SlabCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Graphical (Counts)
open Variables (Scales)

/-- Conditional on the ordinary marked line, physical scales, clock
law, fixed-duration single-bin moment and ordinary slab estimates. -/
def ConditionalFreeTimes.{u} : Prop :=
  LineInput.{u} →
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let g := Cell.stored N B
      let f := Prod.map g g
      let R := P.prod P
      let Q := P.map g
      let μ := Q.prod Q
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v → Diameter.ClockLaw μ → Diameter.Bins R f S (v 0) →
        Interior.Costs R f S v → Estimate μ S (v 0)

end TetrominoDeposition.Shells.Free
