module

public import TetrominoDeposition.Cell.Trajectory

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- All admissible realizations give the same joint input and output law
up to horizontal translation. In particular, every site variance agrees. -/
theorem lawTransfer : LawTransfer := by
  intro α S _ P _ N B hn T _ Q _ M D hm d
  refine ⟨input_law (shifted_inputs hn d) hm, ?_⟩
  intro H G hh hg
  obtain ⟨U, hu⟩ := reader_exists
  have h := joint_trajectory hu hn hm hh hg d
  refine ⟨h, ?_⟩
  intro i t
  have hf : Measurable (fun z : (Counts × Bits) × Heights => (z.2 i t : ℝ)) :=
    (measurable_of_countable (fun x : ℕ => (x:ℝ))).comp measurable_snd.eval.eval
  exact (h.comp hf).variance_eq

end TetrominoDeposition.Cell
