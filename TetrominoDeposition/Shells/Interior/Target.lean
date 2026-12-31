/-
Le Chen. Conditional covering, separation and meetings on the interior. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Transfers
public import TetrominoDeposition.Shells.Interior.Flow
public import TetrominoDeposition.Shells.Interior.Midpoints
public import TetrominoDeposition.Shells.Interior.Proximity
public import TetrominoDeposition.Shells.Interior.Cylinder
public import TetrominoDeposition.Shells.Interior.InteriorLine
public import TetrominoDeposition.Shells.Interior.SlabCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

open Graphical (Counts)
open Variables (Scales)

/-- Conditional only on the ordinary line model, finite certificate
comparison and the indicated earlier estimates. The two continuum
transfers are separate obligations. -/
def ConditionalInterior.{u} : Prop :=
  Cell.CertificateComparison → LineInput.{u} →
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let g := Cell.stored N B
      let f := Prod.map g g
      let R := P.prod P
      let μ := (P.map g).prod (P.map g)
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, Diameter.Inputs R f S v →
        PairControl R f S (v 0) → Force R f S (v 0) → Costs R f S v →
          Cover μ S ∧ Separation μ S ∧ CloseLimit μ S (v 0) ∧ Inside μ S

end TetrominoDeposition.Shells.Interior
