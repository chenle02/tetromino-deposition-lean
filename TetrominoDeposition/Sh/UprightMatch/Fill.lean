/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchFill.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Shift
public import TetrominoDeposition.Sh.UprightMatch.Outer
public import TetrominoDeposition.Shells.Variables.Passive

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Shells Shells.Variables CuttingPlanarity

/-- The cost of a path with its end layers known. -/
lemma cost_ends {p : History} {a b : Layer} (h1 : p.first = a) (h2 : p.last = b) (v : ℝ) :
    cost v p = v*(time b-time a) - pay p := by
  rw [cost,History.duration,h1,h2]

lemma cost_at {p : History} {a b : ℝ} (h1 : p.first = before a) (h2 : p.last = before b) (v : ℝ) :
    cost v p = v*(b-a) - pay p := cost_ends h1 h2 v

end TetrominoDeposition.Sh.Upright.MatchPort
