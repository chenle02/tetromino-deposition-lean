/-
Le Chen. Unit (iii) AffineTails closure: unconditional proof from the confirmed proof of
`NearbySlopes` (`nearbySlopes` in `Speed.NearbyProof`).
-/

module

public import TetrominoDeposition.Speed.AffineTailsProof
public import TetrominoDeposition.Speed.NearbyProof

@[expose] public section
noncomputable section

open TetrominoDeposition.Speed

namespace TetrominoDeposition.Speed

universe v

theorem affineTails : AffineTails.{v} := affineTails_of nearbySlopes

end TetrominoDeposition.Speed
