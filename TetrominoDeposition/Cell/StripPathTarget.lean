/-
Le Chen. Visits of the chosen maximizing word on a regular grid. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidStripsTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- One decomposition works for every strip and every slope of the
moving coordinates. The earlier interval contains a launch at a cut.
Both positions at a jump are allowed by piecePositions. -/
def StripPath : Prop :=
  ∀ (n : Counts) (b : Bits) (T s : Time) (j : ℕ) (u : ℝ) (l : List ℤ),
    T = (j:Time)*s →
    wordValue 0 l ∈ routes n (marks b) 0 T 0 →
    wordPay u l = recordScore T u (n,marks b) →
    ∃ x k : ℕ → ℤ, optimalPieces n (marks b) u T s j x k ∧
      ∀ i < j, ∀ (ν : ℝ) (W : ℕ) (a : ℤ),
        let r := (i:Time)*s
        let t := ((i+1:ℕ):Time)*s
        ¬ avoids (stripTimes T r t ν W a) n b true T 0 l →
        ∃ p ∈ piecePositions n (marks b) T ν r t (x i) (x (i+1)) (k i),
          p ∈ Ico ((a:ℝ)*W) (((a:ℝ)+1)*W)

end TetrominoDeposition.Cell
