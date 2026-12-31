/-
Le Chen. Statement only: L:mix-exchange from its named inputs. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutMeetingsTarget
public import TetrominoDeposition.Mix.CutOptionsTarget
public import TetrominoDeposition.Mix.ExchangeRadiiTarget
public import TetrominoDeposition.Mix.ShellTestsTarget

@[expose] public section

namespace TetrominoDeposition.Mix

/-- L:mix-exchange from the scale (B9), the options and the meetings at a cut (D9), the matching
(D10) and the shell tests. The clocks are the coordinates of the space, so all are used at the
lowest universe. -/
def UniformRadiiSupply : Prop :=
  UniformScale.{0} → UniformOptions.{0} → UniformCutMeetings.{0} → UniformCutMatch.{0} →
    UniformShellTests.{0} → UniformRadii

end TetrominoDeposition.Mix
