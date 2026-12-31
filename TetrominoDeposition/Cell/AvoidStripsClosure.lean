/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidComparison
public import TetrominoDeposition.Cell.AvoidEvents

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem avoidStrips : AvoidStrips := by
  refine ⟨strip_interval,fun T u => ⟨avoidPath T u,avoid_path_meas T u,
    fun _ => avoid_path_spec T u,?_⟩⟩
  intro F hf
  refine ⟨avoidFamily T F,avoidBest T u F,avoid_family_meas T hf,avoid_visit_meas hf T u,
    avoid_pick_meas T u hf some none,?_,?_,?_⟩
  · intro x hx
    exact ⟨fun _ => avoid_family_iff hx,fun _ h => avoid_family_route hx h,
      avoid_best_spec hx T u F⟩
  · exact fun _ _ hx hy he => ⟨avoid_family_same hx hy he,avoid_best_same hx hy he u⟩
  · intro side m z q J
    exact ⟨avoid_ramp_meas hf T u side m z q,
      fun _ hx hd d => avoid_compare T u F side m z q hx hd d⟩

end TetrominoDeposition.Cell
