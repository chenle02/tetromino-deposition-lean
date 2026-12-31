/-
Le Chen. Separation and the mean under the physical far law. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleSeparatedMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical

open Triple

/-- On one tail the two joint independences hold and the endpoint
difference is integrable with zero mean. -/
theorem tripleSeparated.{u} : TripleSeparated.{u} := by
  intro b ε D he hb α Ω _ P _ data ν _ row hB hc hw hl hr
  subst b
  intro r Λ
  rw [Separated, ← eventually_and]
  filter_upwards [hr, Separation.radius_ge_two he hb, Separation.integrable_ends he hb hl]
    with n ha hn hi
  have h := Separation.sample_law hc ν ha n (r n)
  obtain ⟨h₁,h₂⟩ := Separation.image_pairs hc hw hn h
  obtain ⟨hz,hj⟩ := Separation.image_mean hc hw h hi.1 hi.2
  exact ⟨⟨h₁,h₂,hz⟩,hj⟩

end TetrominoDeposition.Endgame
