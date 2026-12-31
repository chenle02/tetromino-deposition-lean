/-
Le Chen. T4 of the short route, last part: the point tails of the geometric model.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Join
public import TetrominoDeposition.Goe.GeoTail.Tail
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Goe.GeoTail

/-- The lower tail holds. -/
theorem lowerTail : LowerTail :=
  ⟨10000000000000, by norm_num, fun _ _ _ _ _ hw i l _ _ _ hL hu => lower_tail hw i l hL hu⟩

/-- **Point tails** (T4), the statement. -/
theorem pointTail : Geo.PointTail := pointTail_of_lower lowerTail

end TetrominoDeposition.Goe.GeoTail
