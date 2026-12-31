/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.InnerInclusion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem innerSlopes : InnerSlopes := by
  intro v hv a s X h ha hs hh J L R d
  obtain ⟨x,hx,he,_⟩ := best_point hv ha s X
  exact ⟨⟨x,hx,he⟩,near_interval hv ha hs hh X,level_length hv ha hs hh X,
    fun _ h₁ _ h₂ => level_distance hv ha hs hh h₁ h₂,
    fun _ _ h₁ h₂ h₃ => middle_comparison hv ha hs hh h₁ h₂ h₃⟩

end TetrominoDeposition.Cell
