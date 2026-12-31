/-
Le Chen. L:jar-reward for each of the 40 marked pieces, by enumeration, and the offsets the
section fixes before it. Book, Chapter 13. Targets: `JarOffsets`, `JarReward`.
-/
module

public import TetrominoDeposition.EveryJar.RewardTarget

@[expose] public section

namespace TetrominoDeposition.EveryJar

open Graphical Landing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem jar_offsets : JarOffsets := by
  unfold JarOffsets
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem jar_reward : JarReward := by
  unfold JarReward
  decide

end TetrominoDeposition.EveryJar
