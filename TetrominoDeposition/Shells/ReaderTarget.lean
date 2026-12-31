/-
Le Chen. S0 supplier boundary and conditional continuum certificate obligations. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Crossings
public import TetrominoDeposition.Shells.Uses
public import TetrominoDeposition.Cell.HalfSwapLaw
public import TetrominoDeposition.Cell.VelocityTarget
public import TetrominoDeposition.Cell.CertificateTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells

open Graphical (Counts)

/-- Line writer's interface. Search is asserted on the original
sample space. The two clock halves are independent. -/
def LineInput.{u} : Prop :=
  PassageAgreement ∧
  (∀ X, RegularAxis X → Cutting X ∧ Planarity X) ∧
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let h := Cell.stored N B
      ∀ᵐ w ∂P.prod P, RegularAxis (h w.1, h w.2) ∧ FiniteSearch (h w.1, h w.2)

/-- Conditional obligations for the second writer in S4 and S6.
The finite comparison is a line input. Neither continuum transfer
is assumed by the other. -/
def ConditionalTransfers.{u} : Prop :=
  Cell.CertificateComparison → LineInput.{u} →
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let Q := P.map (Cell.stored N B)
      let μ := Q.prod Q
      let v := Cell.velocity P N (Cell.marks ∘ B) 0
      (CrossingTransfer μ v ∧ SpacingTransfer μ v) ∧ UseTransfer μ v

end TetrominoDeposition.Shells
