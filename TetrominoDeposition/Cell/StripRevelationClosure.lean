/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripConvergence

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem stripRevelation : StripRevelation.{v} := by
  intro α Ω _ P _ N M hc μ W B X hw _hb hx h D
  have hm := record_meas (cell_inputs hc)
  have hp : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hi : iIndepFun wholeRow μ := whole_push hc
  have hu := row_mem hx h
  refine ⟨fun S => ⟨rowMean_meas μ S hx,rowMean_sees μ S X,rowMean_bound hi S h,
    fun Y _ hy he => read_product hi hx h hy he⟩,?_,
    fun _ _ hne => strip_distinct hi hx h W hne,strip_limit hi hw hu⟩
  intro i
  exact ⟨stripDiff_meas μ W hx i,stripDiff_sees μ W X i,stripDiff_bound hi W h i,
    strip_erase hi W (hu.integrable one_le_two) i,fun Y _ hy he => strip_test hi hx h hy he⟩

end TetrominoDeposition.Cell
