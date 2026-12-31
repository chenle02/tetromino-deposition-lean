/-
Le Chen. A confined one-cell route with prescribed weak sign. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ClockInput
public import TetrominoDeposition.Ages.SlabCut
public import TetrominoDeposition.Cell.VisitWord

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

/-- The predecessors are in reverse time order, including zero offsets
for stays. After the last step the trace remains at the starting site. -/
def confined (W : ℝ) (cs : List ℤ) (y : ℤ) : Prop :=
  ∀ j : ℕ, |(tracedSites cs y j : ℝ)| ≤ W

variable {Ω : Type*} [MeasurableSpace Ω]

def boxReward (X : Diagram Ω) (a t W b : ℝ) (pos : Bool) : Set Ω :=
  {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧ (if pos then y ≤ x else x ≤ y) ∧
    ∃ (cs : List ℤ) (k : ℤ), Route (X.N ω) (marks (X.B ω)) (X.slab a t).val.1 y
      (Ioc (X.slab a t).val.1 (X.slab a t).val.2) cs x k ∧
      confined W cs y ∧ b ≤ X.d*k-X.drift*t}

end TetrominoDeposition.Ages.Diagram
