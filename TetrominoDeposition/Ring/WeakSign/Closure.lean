/-
Le Chen. A single cell, the doubled ring and the infinite line. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.WeakSign.Target
public import TetrominoDeposition.Ring.WeakSign.Means

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical WeakSign

/-- The two mean comparisons divided by one common physical time
give the weak speed inequalities at every admissible one-cell width. -/
theorem weakSign.{u} : WeakSign.{u} := by
  intro α hα
  refine ⟨Cell.bits_exist α,?_⟩
  intro S _ P _ N B h L _ hL
  have hd : 3 ≤ 2*L := by omega
  have h₂ := column_limit h hd
  exact ⟨le_of_tendsto_of_tendsto' (column_limit h hL) h₂ fun t =>
      div_le_div_of_nonneg_right (mean_double h hL t) t.coe_nonneg,
    le_of_tendsto_of_tendsto' h₂ (line_limit_mean h hα) fun t =>
      div_le_div_of_nonneg_right (mean_line h hα hd t) t.coe_nonneg⟩

end TetrominoDeposition.Ring
