/-
Le Chen. Proof: L:mix-motion and L:mix-a31 from their inputs. Statement:
Mix/PathMotionTarget.lean.
-/
module

public import TetrominoDeposition.Mix.PathMotionTarget
import TetrominoDeposition.Mix.PathMotionClosure
import TetrominoDeposition.Mix.PathMoments
import TetrominoDeposition.Mix.StripClosure

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

/-- **L:mix-motion**: E:mix-41 and E:mix-42. -/
theorem motionSupply.{v} : MotionSupply.{v} := fun hS hD hR =>
  have h := PathMotion.uniform_motion hS hD hR
  ⟨h, PathMotion.uniform_moments hS hR h⟩

/-- **L:mix-a31**. -/
theorem stripLossSupply.{v} : StripLossSupply.{v} := StripLoss.uniform_strip

end TetrominoDeposition.Mix
