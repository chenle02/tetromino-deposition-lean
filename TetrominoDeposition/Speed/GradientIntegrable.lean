/-
Le Chen. Every gradient of the sticky diagram, at every age and slope, is integrable: it is d
times a difference of two line scores plus the slope, and each line score is integrable
(ScoreLaws). (M2).
-/
module

public import TetrominoDeposition.Speed.ProfileDynamics
public import TetrominoDeposition.Cell.ScoreClosure
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

lemma lineScore_integrable (z : ℤ) (w : Window) (u : ℝ) :
    Integrable (fun ω => lineScore (X.N ω) (marks (X.B ω)) z w .output u) X.law :=
  ((scoreLaws.{v}.2.2 (cellLaw X.α) Ω X.law X.N (marks ∘ X.B) (cell_inputs X.clocks)).2
    z w .output u).1

/-- Every gradient is integrable. -/
theorem gradient_integrable (a p u : ℝ) (y : ℤ) : Integrable (X.gradient a p u y) X.law := by
  have h1 := lineScore_integrable X (y+1) (X.slab a p) (u / X.d)
  have h0 := lineScore_integrable X y (X.slab a p) (u / X.d)
  have e : X.gradient a p u y = fun ω => X.d * (lineScore (X.N ω) (marks (X.B ω)) (y+1)
      (X.slab a p) .output (u / X.d) - lineScore (X.N ω) (marks (X.B ω)) y (X.slab a p)
      .output (u / X.d) + u / X.d) := by
    funext ω; rfl
  rw [e]
  exact ((h1.sub h0).add (integrable_const _)).const_mul _

end TetrominoDeposition.Speed
