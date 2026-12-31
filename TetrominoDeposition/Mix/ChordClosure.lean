/-
Le Chen. UniformChord proved: parts A, B and C together. Book, Chapter
14, P:power-chord.
-/
module

public import TetrominoDeposition.Mix.RunSites
public import TetrominoDeposition.Mix.JoinClosure
public import TetrominoDeposition.Mix.MedianClosure

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

universe v

/-- L:power-prescribed. -/
theorem uniformJoin : UniformJoin.{v} := join_of_run uniformRun

/-- L:power-many. -/
theorem uniformMany : UniformMany.{v} := many_of_join uniformJoin

/-- L:power-median. -/
theorem uniformMedian : UniformMedian.{v} := median_of_parts uniformMany uniformJoin

/-- P:power-chord, the statement, without hypotheses. -/
theorem uniformChord : UniformChord.{v} := chord_of_run uniformMedian uniformMedian uniformRun

end TetrominoDeposition.Mix
