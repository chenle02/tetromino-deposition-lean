/-
Le Chen. L:large-words. Book, Chapter 7. Statement only.
-/
module

public import TetrominoDeposition.FiniteRing.SmallWordsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.FiniteRing

open Graphical TetrominoDeposition.Ring

/-- The threshold uses the total interaction mass and all 38 interacting marks. -/
def Heavy (μ : Measure Mark) (g : Mark) : Prop :=
  Cell.interacting g ∧ interactionMass μ / 38 ≤ μ.real {g}

/-- L:large-words. A qualifying mark exists, and any chosen one works. -/
def LargeWords : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ],
    Admissible L μ → 10 ≤ L → 0 < interactionMass μ →
      (∃ g, Heavy μ g) ∧
      ∀ g, Heavy μ g →
        let w : ℤ := Landing.width g
        let S := band L 0 (2 * w)
        let P := band L (-6) (3 * w + 1)
        ∃ fast slow : List (Letter L),
          WordPair fast slow S P ∧ (∀ g', isolatedFrom fast slow P g') ∧
          fast.length ≤ 44 ∧ ∀ a ∈ fast ++ slow, a.2 = g

end TetrominoDeposition.FiniteRing
