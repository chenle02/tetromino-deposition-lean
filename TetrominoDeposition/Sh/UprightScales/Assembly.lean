/-
Le Chen. I4a, S1 and S2 of P:sh-bar-contact, Chapter 20. Q0 applies to the move reward
3/4. The four remaining hypotheses are I1, I2, I3a and I3b.
-/
module

public import TetrominoDeposition.Sh.AnchorProof
public import TetrominoDeposition.Sh.UprightScales.EnvelopeAndRatios
public import TetrominoDeposition.Sh.UprightScales.FlatPathTest
public import TetrominoDeposition.Sh.UprightScales.ChoicesAndSteering
public import TetrominoDeposition.Sh.UprightScales.Multiplier
public import TetrominoDeposition.Sh.UprightScales.StationaryComparison
public import TetrominoDeposition.Sh.UprightScales.EntirePath
public import TetrominoDeposition.Sh.UprightScales.FromParts

@[expose] public section
set_option autoImplicit false

namespace TetrominoDeposition.Sh

open UprightScales

/-- Preliminary scales for the upright bar. The cap and the constants precede the clocks. -/
theorem uprightEnvelopeFromTilts.{u} : UprightEnvelopeFromTilts.{u} := by
  intro h₁ h₂ h₃a h₃b
  exact fromParts envelopeAndRatios flatPathTest choicesAndSteering multiplier
    stationaryComparison entirePath anchorLayer h₁ h₂ ⟨h₃a,h₃b⟩

end TetrominoDeposition.Sh
