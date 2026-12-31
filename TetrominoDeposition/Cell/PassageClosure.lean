/-
Le Chen. Book, Chapter 4, fixing either end of a path. Path and flow conventions from
Graphical.Target.
-/
module

public import TetrominoDeposition.Cell.Tilt
public import TetrominoDeposition.Cell.PassageSum
public import TetrominoDeposition.Cell.Stay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The deterministic incoming part of the two searches on the line. -/
theorem passageComposition : PassageComposition := by
  refine ⟨flow realStep,real_flow_causal,fun n hn b =>
    ⟨flow_evolves reads_real hn b,?_⟩⟩
  intro s t hst y
  exact ⟨starts_finite hn hst, passage_stay hn hst,
    fun _ => ⟨passage_bot,fun _ => passage_coe hn hst,passage_instant hn,
      fun _ hr => through_cut hn hr.1 hr.2⟩,
    profile_max hn,tilted_incoming hn hst⟩

end TetrominoDeposition.Cell
