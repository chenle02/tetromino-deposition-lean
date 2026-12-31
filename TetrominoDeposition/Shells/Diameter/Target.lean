/-
Le Chen. Conditional estimates near the best score. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Bounds
public import TetrominoDeposition.Shells.Diameter.Intervals
public import TetrominoDeposition.Shells.Diameter.Panels

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

open Graphical (Counts)

/-- The line estimates all concern ordinary clocks. No hypothesis on
the concentration or separation of contenders occurs here. -/
structure Inputs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → AxisZ) (S : Scales) (v : ℝ → ℝ) : Prop where
  physical : S.Physical v
  clocks : ClockLaw (P.map f)
  ordinary : Ordinary P f S (v 0)
  bins : Bins P f S (v 0)
  gain : ConfinedGain (P.map f) S (v 0)

/-- Conditional small intervals and separation of contenders.
The first estimate is for both layouts. Both remaining estimates
are for prices on whole pairs. -/
def ConditionalDiameter.{u} : Prop :=
  LineInput.{u} →
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let h := Cell.stored N B
      let f := Prod.map h h
      let Q := P.map h
      let μ := Q.prod Q
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, Inputs (P.prod P) f S v →
        ∀ p K κ : ℝ, 1 ≤ p → 1 ≤ K → κ ∈ Ioo (0:ℝ) (1/2) →
          SmallInterval μ S p K κ ∧ PairCut μ S K ∧ PairLayers μ S K

end TetrominoDeposition.Shells.Diameter
