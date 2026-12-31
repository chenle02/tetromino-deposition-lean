/-
Le Chen. The sticky speed is 1-Lipschitz in the slope (I7L). Book, Chapter 14, L:power-score
("convex, even and 1-Lipschitz in u"). Stated in the objects and units of the speed clause of
`Ages.Diagram.SpeedInput` (Ages/ScoreInput.lean:50), so that clause follows by application:
`fun u v => h Ω X u v`.
-/
module

public import TetrominoDeposition.Ages.StickyClock

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Speed

open Ages

/-- I7L: on every diagram the sticky speed is 1-Lipschitz in the slope. -/
def SpeedLipschitz.{v} : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω) (u w : ℝ),
    |X.speed u - X.speed w| ≤ |u - w|

end TetrominoDeposition.Speed
