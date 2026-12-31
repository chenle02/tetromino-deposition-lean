/-
Le Chen. The stationary law used in the line estimates and doubling. Book, Chapters 15 and 16.
-/
module

public import TetrominoDeposition.Cell.CommonStationaryTarget
public import TetrominoDeposition.Cell.PhysicalScaleTarget
public import TetrominoDeposition.Cell.IncrementLowerTarget
public import TetrominoDeposition.Cell.StationaryRoughnessTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical Ages

universe u

/-- Choose the sticky law and its physical rescaling at a fixed positive
fraction before choosing a clock space. The same physical law supplies F16
at the common speed v 0 and retains the invariant profile at every age. -/
def CommonRoughness : Prop :=
  CommonStationary.{u} →
    ∀ α : unitInterval, 0 < (α : ℝ) →
    ∃ ν σ : Measure (Profile ℝ),
      σ = ν.map (fun Y i => Y i / Real.sqrt (α : ℝ)) ∧
      (AtFraction.{u} α fun X =>
        X.FlatLimit ν ∧ X.Invariant ν ∧ physicalLaw X ν = σ ∧ StationaryPhysical X ν) ∧
      ∀ v : ℝ → ℝ, CommonVelocityOn.{u} α v →
        FlatSpatialMoments.{u} α → IncrementSave.{u} α → IncrementPrices.{u} α →
        StationaryRoughness.{u} α (v 0) σ

end TetrominoDeposition.Cell
