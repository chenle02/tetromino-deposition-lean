/-
Le Chen. Reset of the relative profile in two sweeps. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.ModelTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ}

/-- Starting at a+n−1, descend one site at a time down to a.
A zero-length sweep is empty. -/
def sweep (g : Mark) (a : ZMod L) : ℕ → List (Letter L)
  | 0 => []
  | n+1 => sweep g (a+1) n ++ [(a,g)]

def resetWord (L : ℕ) (g : Mark) : List (Letter L) :=
  sweep g 0 L ++ [(0,g)] ++ sweep g 1 (L-1)

def relative (h : Surface L) : Surface L := fun x => h x - h 0

/-- The change in the input may change the final height by one additive
constant. The word is the one specified in the book, with its repeated 0. -/
def TwoSweeps : Prop :=
  ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ g, Landing.width g < L → Cell.interacting g →
    let w := resetWord L g
    w.length = 2 * L ∧ Fits w ∧
      ∃ (v : Surface L) (Y : Surface L → ℝ), ∀ h, run w h = (fun x => v x + Y h) ∧
        relative (run w h) = relative v

end TetrominoDeposition.Ring
