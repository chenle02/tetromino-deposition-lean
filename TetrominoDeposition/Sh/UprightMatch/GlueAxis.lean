/-
Le Chen. T:sh-order, I14b, I14c. The return test of the bar reads only
the launches near the cut. The bar form of a part of Exchange/MatchGlueAxis.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Exchange.MatchGlueAxis
import TetrominoDeposition.Shells.Variables.PathMatch

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

variable {h r : ℝ}

/-- `Swaps.Returns` reads the launches at |t| ≤ hr only. -/
theorem returns_congr {X Y : AxisZ} {v W B K η : ℝ}
    (he : ∀ t, |t| ≤ h*r → ∀ z, (Launch X t z ↔ Launch Y t z))
    (hX : Swaps.Returns X none v r W B K h η) : Swaps.Returns Y none v r W B K h η := by
  intro i hi a c ha hc ta tc
  obtain ⟨p,hp,cp⟩ := hX i hi a c ha hc ta tc
  refine ⟨p,persist_ends hp fun t g1 g2 e => he t (abs_le.mpr ⟨?_,?_⟩) _,cp⟩
  · exact ta ▸ time_mono g1
  · exact tc ▸ time_mono g2

end TetrominoDeposition.Sh.Upright.MatchPort
