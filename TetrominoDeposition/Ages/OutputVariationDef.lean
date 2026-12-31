/-
Le Chen. Change in the straight output on adding the pinned input. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StickyClock

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

def changedScore (u T z : ℝ) (i : ℤ) (ω : Ω) : ℝ :=
  X.score 0 (z+T) u i ω - X.score 0 z u 0 ω - X.score z T u i ω

def changedVariation (u T z : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range N,
    |X.changedScore u T z (i+1:ℕ) ω - X.changedScore u T z i ω|

end TetrominoDeposition.Ages.Diagram
