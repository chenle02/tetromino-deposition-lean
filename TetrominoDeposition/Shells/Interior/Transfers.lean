/-
Le Chen. Two continuum comparisons for ordinary crossings. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.ReaderTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

open Graphical (Counts)

/-- The S4 part of S0 ConditionalTransfers. The paths remain on the
original stored line. No covering or limit estimate is a hypothesis. -/
def BandTransfers.{u} : Prop :=
  Cell.CertificateComparison → LineInput.{u} →
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let Q := P.map (Cell.stored N B)
      let μ := Q.prod Q
      let v := Cell.velocity P N (Cell.marks ∘ B) 0
      CrossingTransfer μ v ∧ SpacingTransfer μ v

end TetrominoDeposition.Shells.Interior
