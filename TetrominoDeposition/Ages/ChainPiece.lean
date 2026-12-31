/-
Le Chen. A single full-length piece and its moving terminal box. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.BoxTail
public import TetrominoDeposition.Ages.GuardPenaltyStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable (X)

/-- The zero bin is allowed even if every path reward is negative. -/
def chainPiece (a u r l ξ B : ℝ) (F : Finset ℤ) (n : ℕ) : Set Ω :=
  {ω | n = 0 ∨ ∃ y ∈ F, ∃ x q, X.HasScore a r u x y ω q ∧
    (n:ℝ)*B < q - r*X.speed u + l/2 * |(x:ℝ) - y - ξ*r|}

def chainHigh (a w V B z : ℝ) (F : Finset ℤ) : Set Ω :=
  {ω | ∃ y ∈ F, z*B < X.score 0 a w y ω - a*V}

end Diagram

end TetrominoDeposition.Ages
