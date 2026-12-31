/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.SmallSchedule
public import TetrominoDeposition.Cell.RandomLength

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

universe v

open Competition

theorem pairedWords : PairedWords.{v} := by
  intro d L _ t
  constructor
  · intro n hn B
    have h := raw_schedule hn d L B t
    refine ⟨h,?_⟩
    rw [supplied,ordinary_sublist]
    exact shorten h
  intro α Ω _ P _ N B h p F
  exact supplied_law h d L p t F

end TetrominoDeposition.Cell
