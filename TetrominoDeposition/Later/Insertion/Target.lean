/-
Le Chen. Size of an insertion at a prescribed anchor (L:insertion-size). Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.ModelTarget
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Later

open Graphical Ring

/-- Start flat and use the first m letters. At index m keep only the fresh
mark and launch it at the prescribed x. The norm is over all ring sites. -/
def InsertionSize.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℕ → Letter L), IID P (letterLaw L μ) Z →
  ∀ (m : ℕ) (x : ZMod L),
    let J := fun ω => ‖launch (height (Z ω) m) (x, (Z ω m).2) - height (Z ω) m‖
    Integrable J P ∧ (∫ ω, J ω ∂P) ≤
      min (4 * (L : ℝ)) (4 * (1 + Real.log 6 + 24 * Real.exp 1 * m / L))

end TetrominoDeposition.Later
