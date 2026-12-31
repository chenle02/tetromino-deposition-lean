/-
Le Chen. D and the distance-one consequence. The three outstanding intermediate
implications are explicit in spatialMomentsOfRemainingParts.
-/
module

public import TetrominoDeposition.Sh.Spatial.CountClosure
import TetrominoDeposition.Sh.Spatial.Combine

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.AnchorMoment

universe u

/-- The same count bound feeds the paired estimate and the final
moment conclusion. The paired and vacancy estimates give the price gains. -/
theorem fromParts : FromParts.{u} := by
  intro A B C D H
  have hcount := A H
  obtain ⟨K,hK⟩ := D H (B H hcount) (C H)
  obtain ⟨lam,G,hl,hl',hG,hcnt⟩ := hcount
  exact moments_of_count_and_gains H.words H.layer H.growth H.strict H.lower
    hl hl' hG hcnt hK

/-- Apply Q9a. Discharge Q9b, Q9c and Q9d separately when available. -/
theorem spatialMomentsOfRemainingParts (B : PairFromCount.{u}) (C : VacancyFromPaths.{u})
    (D : GainsFromPair.{u}) (H : Inputs.{u}) : AnchorSpatialMoments.{u} :=
  fromParts countFromTests B C D H

end TetrominoDeposition.Sh.AnchorMoment
