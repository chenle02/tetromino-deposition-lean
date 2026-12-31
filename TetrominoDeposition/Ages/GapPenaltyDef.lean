/-
Le Chen. The displacement penalty on a fixed multiple of the width. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapRow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

def Penalty (β : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n in atTop, ∀ a : ℝ, 0 ≤ a →
      X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ A*Y.W n ∧ |(y:ℝ)| ≤ A*Y.W n ∧
        ∃ q, X.HasScore a (Y.time n) 0 x y ω q ∧
          Y.time n*X.speed 0 + ε*Y.B n - β*Y.H n*|(x:ℝ)-y| < q} ≤ δ

end GapRow

end Diagram

end TetrominoDeposition.Ages
