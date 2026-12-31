/-
Le Chen. Penalized shortfall on an interval of outputs. Book, Chapter 15 (E:fixed-shortfall).
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioTarget
public import TetrominoDeposition.Cell.ShortfallSupplyTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

universe u

/-- Uniform positive shortfall and displacement gain before the lower power ratio. -/
def ScaleShortfallSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ v B : ℝ → ℝ,
    PhysicalScaleProps v B → FixedTailBounds.{u} α v B →
    TwoProfileBounds.{u} α B → FlatSpatialMoments.{u} α →
    ScaleShortfallInput.{u} α v B

end TetrominoDeposition.Cell
