/-
Le Chen. Cut 1 of the invariance half of `LocalLimits` (I1–I4): the conjuncts of
`SlopeInvariant` that need no slope identification. For every slope limit: each coordinate is
integrable (I3), the law is invariant under translation (I2) and under the dynamics on fresh
clocks (I4). The remaining conjuncts (zero means, the current, `SpatialMean`) are I5–I8.
(invariance half).
-/
module

public import TetrominoDeposition.Speed.ShiftLaw
public import TetrominoDeposition.Speed.FirstMoment
public import TetrominoDeposition.Speed.DynamicsLaw
public import TetrominoDeposition.Speed.StationaryGradientsInvariance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Speed

open Graphical Ages

universe v

/-- The cut-1 conjuncts of `SlopeInvariant X u ν` for a slope limit ν. -/
theorem slopeInvariant_partial {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) (u : ℝ)
    (ν : Measure (Profile ℝ)) (hl : SlopeLimit X u ν) :
    (∀ i : ℤ, Integrable (fun P => P i) ν ∧ HasLaw (fun P => repin (shift i P)) ν ν) ∧
    ∀ t : ℝ, 0 ≤ t →
      HasLaw (fun z : Profile ℝ × Ω => repin (evolveAt X u t z.1 z.2)) ν (ν.prod X.law) :=
  ⟨fun i => ⟨slope_coord_integrable hl i, slope_shift X hl i⟩, fun _ ht => slope_dynamics hl ht⟩

end TetrominoDeposition.Speed
