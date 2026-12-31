/- Le Chen. I6. Adapted from Sh/Lower/Brush. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLower.Contest

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical Cell.Competition

/-- Both colours win, the scores differ by 3/4, and the larger of the
two totals still realizes the optimum without this launch. -/
def brush (y a : ℤ) (U V : List Letter) : Prop :=
  let p := contest y (price a) U
  let k := p.cut
  let Y := p.original
  let h := read V
  ∃ l r : ℝ, Y.left k = (l:Value) ∧ Y.right k ≤ Y.left k ∧
    Y.right (k+1) = (r:Value) ∧ Y.left (k+1) < Y.right (k+1) ∧
    |l-r| = 3/4 ∧ ∀ j, Cell.Competition.score Y j + (h j : Value) ≤
      ((max (l+h k) (r+h (k+1)) : ℝ) : Value)

end TetrominoDeposition.Sh.Upright.Ties
