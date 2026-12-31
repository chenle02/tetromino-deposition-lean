/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.JointLetters
public import TetrominoDeposition.Cell.RankSchedule

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

universe v

open Competition

theorem lineWordLaw : LineWordLaw.{v} := by
  intro L _
  constructor
  · intro n hn t C J
    exact ⟨scheduleAt_spec L hn t,scheduleAt_letters L n t⟩
  intro α Ω _ P _ N B h K X
  obtain ⟨hx,hi⟩ := label_joint L h
  refine ⟨(combined_meas L).comp h.1.1,hx,hi,fun t => ?_⟩
  have ht := Ring.total_law L (cell_inputs h).1 t
  exact ⟨ht,hx.prefix_joint (hi.comp (measurable_pi_apply t) measurable_id) ht⟩

end TetrominoDeposition.Cell
