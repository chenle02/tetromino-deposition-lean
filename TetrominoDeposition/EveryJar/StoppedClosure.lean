/-
Le Chen. T:line-variance (c), closed. Eligibility, the decisions in a finite box, the
box removal and the comparison of laws: E:jar-rate and L:jar-law, Book, Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.Stopped.Law

public section

namespace TetrominoDeposition.EveryJar

theorem jarStoppedComparison.{u} : JarStoppedComparison.{u} :=
  ⟨jarEligibility, jarDecisions, jarBoxRemoval, jarStoppedLaw⟩

end TetrominoDeposition.EveryJar
