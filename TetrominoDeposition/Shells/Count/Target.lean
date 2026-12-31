/-
Le Chen. Counting possible meetings conditionally on the exterior. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Bound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

open Graphical (Counts)
open Variables (Scales)

/-- Conditional on the ordinary line inputs used in S5 and S6.
The common launch, translated insertion and free-time estimates
are to enter by proof. -/
def ConditionalCount.{u} : Prop :=
  Cell.CertificateComparison → LineInput.{u} →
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
        Diameter.ConfinedGain μ S (v 0) → Interior.Costs R f S v → Estimate.{u} R f μ S (v 0)

end TetrominoDeposition.Shells.Count
