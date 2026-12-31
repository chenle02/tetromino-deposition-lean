/-
Le Chen. T:line-variance (c), proof: the five parts together. Book, Chapter 13 (S:jar-more,
L:jar-law, Step 3).
-/
module

public import TetrominoDeposition.EveryJar.CandidateProposals
public import TetrominoDeposition.EveryJar.CandidateSearch

@[expose] public section
noncomputable section

set_option autoImplicit false

universe v

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Retention

/-- C2 of T:line-variance (c), for every joint law of the marks. -/
theorem jarCandidates : JarCandidates.{v} :=
  ⟨jarSplit, jarMaskReaders, jarMarkLaw, jarProposalLaw, jarSearches⟩

end TetrominoDeposition.EveryJar
