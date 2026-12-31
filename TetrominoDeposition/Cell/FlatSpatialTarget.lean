/-
Le Chen. Moments of flat spatial increments from the three contact estimates and the
first bond. Book, Chapter 15: T:fixed-space, its weights and its higher-moment step. The
statement composes `IncrementSupply` and `FlatSpatialFromWeights`; the finite moments at a
fixed age are a theorem.
-/
module

public import TetrominoDeposition.Cell.IncrementSupplyTarget
public import TetrominoDeposition.Cell.ShortfallSupplyTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

universe u

/-- `FlatSpatialMoments` for a positive fraction, conditional on four named inputs, proved in other
files: the three contact estimates of `IncrementSupply` and the moments of the first bond. Nothing
else is assumed. -/
def FlatSpatialFromContacts : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → PricedContacts.{u} α → PairedContacts.{u} α →
    RoughContacts.{u} α → FirstBond.{u} α → FlatSpatialMoments.{u} α

end TetrominoDeposition.Cell
