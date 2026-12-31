/-
Le Chen. P:tt-match, from the prescribed lines of X09: the eight changes and the joining
proposition. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchFromJoining
public import TetrominoDeposition.Exchange.MatchGlue

@[expose] public section

namespace TetrominoDeposition.Exchange.Match

/-- X10. -/
theorem matchSupply.{u} : MatchSupply.{u} := matchSupply_of_joining joiningSupply

end TetrominoDeposition.Exchange.Match
