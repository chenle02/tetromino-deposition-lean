module

public import TetrominoDeposition.Cell.FiniteAssociation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Positive association for a finite family of measurable clock
events with the same direction of monotonicity under insertion. -/
theorem association : Association := by
  intro α Ω _ P _ N B h X
  refine ⟨atomOrder h, ?_⟩
  intro ι _ up D hm hd
  have e := (family_bound h D hm hd Finset.univ).2.2
  have he : clocksOf N B ⁻¹' (⋂ i ∈ (Finset.univ : Finset ι), D i) =
      {ω | ∀ i, X ω ∈ D i} := by
    ext ω
    simp [X,clocksOf]
  rw [he] at e
  exact e

end TetrominoDeposition.Cell
