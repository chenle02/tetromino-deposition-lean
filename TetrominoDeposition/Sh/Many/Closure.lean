/-
Le Chen. P:sh-chord A2, Chapter 20. L:power-prescribed and L:power-many (Chapter 14) for the centred
tilt of a general jar. Physical units.
-/
module

public import TetrominoDeposition.Sh.Many.Prescribed
public import TetrominoDeposition.Sh.Many.Terminals
public import TetrominoDeposition.Sh.ReachProof
public import TetrominoDeposition.Sh.Speed.Shape

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Link

/-- K1 and K2a supply the depth for MarkRun. A1 contributes its width
clause when passing from prescribed sites to many terminals. -/
theorem markPrescribedAndMany.{w} :
    SlopeInterval → Speed.Comparison.{w} → MarkPrescribedAndMany.{w} := by
  intro hA hC
  have hG : Speed.Growth.{w} := (Speed.speedFromReach chordReachLaw).2
  have hP := Many.prescribed hG (markRun hC)
  exact ⟨hP,Many.terminals hA.2.1 hP⟩

end TetrominoDeposition.Sh.Link
