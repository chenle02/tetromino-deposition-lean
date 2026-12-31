/-
Le Chen. L:power-invariant at fraction zero: the assembly of `ZeroStationary` and the lower bound
for the mean gain.
We follow S. Chatterjee, Existence of stationary ballistic deposition on the infinite lattice
(2023), in obtaining an invariant law by averaging over time.
-/
module

public import TetrominoDeposition.Mix.ZeroAssembly
public import TetrominoDeposition.Mix.ZeroGainLow

@[expose] public section

namespace TetrominoDeposition.Mix

universe u

/-- **L:power-invariant at α = 0.** -/
theorem zeroStationary : ZeroStationary.{u} := ZeroRays.stationary_of_gain ZeroRays.averageGain

end TetrominoDeposition.Mix
