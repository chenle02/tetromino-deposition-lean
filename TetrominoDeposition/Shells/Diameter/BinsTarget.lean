/-
Le Chen. The penalty for paths starting in one bin, on any panel. Book, Chapter 16, from
E:fixed-penalty (Chapter 15).
-/
module

public import TetrominoDeposition.Cell.IntervalPenalty
public import TetrominoDeposition.Shells.ReaderTarget
public import TetrominoDeposition.Shells.Diameter.Panels

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Shells.Diameter

open Graphical (Counts)
open Variables (Scales)

universe u

/-- E:fixed-penalty for the forward clocks gives `Bins` for the pair of
halves, at the same speed at zero and the same scale. -/
def PhysicalBins : Prop :=
  LineInput.{u} →
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let h := Cell.stored N B
      ∀ (S : Scales) (v : ℝ → ℝ), S.Physical v →
        ∀ t₀ C c : ℝ, 0 < C → 0 < c → Cell.IntervalPenalty P N B (v 0) S.B t₀ C c →
          Bins (P.prod P) (Prod.map h h) S (v 0)

end TetrominoDeposition.Shells.Diameter
