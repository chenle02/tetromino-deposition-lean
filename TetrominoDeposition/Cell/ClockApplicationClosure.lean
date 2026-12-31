/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.PriceFibres

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

theorem clockApplication : ClockApplication.{v} := by
  refine ⟨chronologicalTrials,?_⟩
  intro Λ r T hrt u α β δ Ω _ P _ N B R h hr H Q J C S A k
  obtain ⟨hc,hc'⟩ := cost_bound h hr Λ δ u hrt
  obtain ⟨_,ms,ma⟩ := clock_readers h hr Λ δ u r T
  have hf := compare_trials h hr Λ δ u hrt
  refine ⟨hc,hc',stop_integrable ms,?_,ma,?_⟩
  · exact (hf 0 (fun _ => 0) measurable_const (fun _ => ⟨le_rfl,le_rfl⟩)).2.2
  · intro m F mf ht
    exact ⟨(hf m F mf ht).1,(hf m F mf ht).2.1⟩

end TetrominoDeposition.Cell
