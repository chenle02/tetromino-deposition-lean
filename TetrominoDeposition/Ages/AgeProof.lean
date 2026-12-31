/-
Le Chen. Conditional ages and horizon estimates on the line at a fixed fraction. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.AgeTarget
public import TetrominoDeposition.Ages.AllHorizons
public import TetrominoDeposition.Ages.FlatResults

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages

universe v

/-- Conditional on the primitive age inputs. The same cap works for every
admissible exponent. Only the flat conclusions use the stationary input
and initial growth. -/
theorem conditionalAges : ConditionalAges.{v} := by
  intro α hα a ha γ hγ hi
  obtain ⟨cap,hcap,hall⟩ := Diagram.all_horizons hα ha hi
  exact ⟨cap,hcap,hall,Diagram.flat_results hα ha hγ hi hcap hall⟩

end TetrominoDeposition.Ages
