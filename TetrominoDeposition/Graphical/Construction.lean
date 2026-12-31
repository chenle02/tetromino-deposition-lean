/- Graphical construction for the forty marks, with the row update of Chapter 2. The proposition is
in Graphical.Target. -/
module

public import TetrominoDeposition.Graphical.Paths

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Graphical

local instance : TopologicalSpace Column := columnTopology
local instance : DiscreteTopology Column := ⟨rfl⟩

/-- L:graphical for the specified landing formula, uniformly in the
initial columns, starting time, and the probability law of the marks. -/
theorem graphicalConstruction.{u} : GraphicalConstruction.{u} := by
  refine ⟨step_bounds, fun μ hm => inputs_exist μ, fun _ _ _ _ _ h => depth_and_good h,
    flow raise, flow deposit, flow_causal reads_raise, flow_causal reads_deposit,
    fun n hn b => ⟨flow_evolves reads_raise hn b, path_formula hn b,
      flow_evolves reads_deposit hn b, ?_⟩⟩
  intro s v t
  funext x
  exact ((flow_answer reads_deposit hn b s v t x).top.flow_eq reads_raise hn.1).symm

end TetrominoDeposition.Graphical
