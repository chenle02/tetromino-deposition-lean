/-
Le Chen. At slope zero the new limit and invariance notions are the `Diagram.FlatLimit` and
`Diagram.Invariant`. Proof of `SlopeZeroReduction`. (M1).
-/
module

public import TetrominoDeposition.Speed.StationaryGradientsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Speed

open Graphical Ages

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

lemma evolveAt_zero : evolveAt X 0 = fun t P ω y => X.evolve t P ω y := by
  funext t P ω y
  simp [evolveAt]

lemma currentAt_zero : currentAt X 0 = X.current := by
  funext t i z
  simp [currentAt, evolveAt_zero, Diagram.current]

lemma slopeLimit_zero (ν : Measure (Profile ℝ)) : SlopeLimit X 0 ν ↔ X.FlatLimit ν :=
  Iff.rfl

lemma slopeInvariant_zero (ν : Measure (Profile ℝ)) :
    SlopeInvariant X 0 ν ↔ X.Invariant ν := by
  unfold SlopeInvariant Diagram.Invariant
  rw [currentAt_zero, evolveAt_zero]

theorem slopeZeroReduction.{v} : SlopeZeroReduction.{v} :=
  fun _ _ X ν => ⟨slopeLimit_zero X ν, slopeInvariant_zero X ν⟩

end TetrominoDeposition.Speed
