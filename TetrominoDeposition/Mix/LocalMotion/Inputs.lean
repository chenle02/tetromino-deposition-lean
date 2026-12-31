/-
Le Chen. Motion test: the upper bound of the speed gap near slope zero
that L:mix-a12 reads. Statement only; no proof is claimed. Book, Chapter 19 (the upper half of
the standing bounds before E:mix-2, from L:power-modulus). It belongs to unit F6.
-/
module

public import TetrominoDeposition.Ages.StickyClock

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Ages (Diagram)

/-- K(u) = g(u) - g(0) ≤ C u^(1+β) for 0 ≤ u ≤ h, with β, C and h common to all positive
fractions and all realizations. -/
def UniformSpeedUpper.{v} : Prop :=
  ∃ β C h : ℝ, 0 < β ∧ 0 < C ∧ 0 < h ∧ h ≤ 1 ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (u : ℝ), 0 ≤ u → u ≤ h →
      X.speed u - X.speed 0 ≤ C * u ^ (1 + β)

end TetrominoDeposition.Mix
