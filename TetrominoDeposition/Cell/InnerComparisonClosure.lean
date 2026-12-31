/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.TrackMinimum
public import TetrominoDeposition.Cell.InnerSlopesClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem trackingStep : TrackingStep := by
  intro v hv a s X h θ ha hs hh hθ hθ' J L R d y w p Z _ hm h₁ h₂ hw t
  have hd : 0 < d := level_length hv ha hs hh X
  have hi : J = Icc L R := near_interval hv ha hs hh X
  have hy : y ∈ Icc (L+d/4) (R-d/4) := by
    unfold y d
    unfold d at hd
    constructor <;> linarith
  obtain ⟨hy',hl,hr⟩ := middle_points hd hy
  rw [← hi] at hy' hl hr
  have hz := piece_width hv ha hθ hd hy'.1 hl hr hm h₁ h₂
  have ht := track_minimum hv ha hs hh hθ hθ' hy' hm hz
  exact ⟨hz,ht,track_excess hw ht⟩

theorem innerComparison : InnerComparison := ⟨innerSlopes,trackingStep⟩

end TetrominoDeposition.Cell
